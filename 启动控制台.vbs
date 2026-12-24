Option Explicit

' Silent Windows launcher for local Web Console (zero hardcoded paths, zero console window flash).
Dim fso, shell, scriptDir, serverScript, pyExe, cmd

Set fso = CreateObject("Scripting.FileSystemObject")
Set shell = CreateObject("WScript.Shell")

scriptDir = fso.GetParentFolderName(WScript.ScriptFullName)
serverScript = fso.BuildPath(scriptDir, "web_server.py")

If Not fso.FileExists(serverScript) Then
    MsgBox "Cannot find web_server.py in: " & scriptDir, vbCritical, "Watch Tasks Console"
    WScript.Quit 1
End If

Function FindInPath(exeName)
    Dim pathEnv, dirs, d, candidate
    pathEnv = shell.ExpandEnvironmentStrings("%PATH%")
    dirs = Split(pathEnv, ";")
    For Each d In dirs
        d = Trim(Replace(d, """", ""))
        If Len(d) > 0 Then
            candidate = fso.BuildPath(d, exeName)
            If fso.FileExists(candidate) Then
                ' Skip Windows Store empty AppExecutionAlias stub if real pythonw exists later
                If InStr(1, LCase(candidate), "\microsoft\windowsapps\", vbTextCompare) = 0 Then
                    FindInPath = candidate
                    Exit Function
                End If
            End If
        End If
    Next
    FindInPath = ""
End Function

pyExe = FindInPath("pythonw.exe")
If Len(pyExe) = 0 Then
    pyExe = FindInPath("pyw.exe")
End If

shell.CurrentDirectory = scriptDir

If Len(pyExe) > 0 Then
    cmd = """" & pyExe & """ """ & serverScript & """"
    shell.Run cmd, 0, False
Else
    On Error Resume Next
    shell.Run "pythonw.exe """ & serverScript & """", 0, False
    If Err.Number <> 0 Then
        Err.Clear
        shell.Run "pyw.exe """ & serverScript & """", 0, False
        If Err.Number <> 0 Then
            MsgBox "Python windowless launcher (pythonw.exe / pyw.exe) was not found in PATH.", vbCritical, "Watch Tasks Console"
            WScript.Quit 1
        End If
    End If
    On Error GoTo 0
End If
