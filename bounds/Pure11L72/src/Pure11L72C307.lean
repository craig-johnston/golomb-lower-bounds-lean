import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218866 : CertTree := (.conflictDup 0 4 6 10)
theorem t218866_ok : checkTreeNode 11 72 14 [6,8,10,1,0,4,13,7,2,3] [] [] t218866 = true := by
  decide +kernel
def t218865 : CertTree := (.conflictDup 1 3 3 6)
theorem t218865_ok : checkTreeNode 11 72 14 [6,8,10,1,13,4,0,7,2,3] [] [] t218865 = true := by
  decide +kernel
def t218864 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t218864_ok : checkTreeNode 11 72 14 [6,8,10,1,0,4,0,7,2,3] [13] [] t218864 = true := by
  decide +kernel
def t205022 : CertTree := (.branch false t218864 [(4,t218865),(6,t218866)])
theorem t205022_ok : checkTreeNode 11 72 13 [6,8,10,1,0,4,0,7,2,3] [] [] t205022 = true := by
  dsimp only [t205022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218864_ok,t218865_ok,t218866_ok]
  decide +kernel
def t180013 : CertTree := (.conflictDup 0 3 7 9)
theorem t180013_ok : checkTreeNode 11 72 12 [3,10,4,1,0,9,7,11,6,2] [] [] t180013 = true := by
  decide +kernel
def t180012 : CertTree := (.conflictDup 2 5 5 7)
theorem t180012_ok : checkTreeNode 11 72 12 [3,10,4,1,11,9,7,0,6,2] [] [] t180012 = true := by
  decide +kernel
def t180011 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180011_ok : checkTreeNode 11 72 12 [3,10,4,1,0,9,7,0,6,2] [11] [] t180011 = true := by
  decide +kernel
def t180010 : CertTree := (.conflictDup 0 3 7 9)
theorem t180010_ok : checkTreeNode 11 72 12 [3,10,4,1,0,7,9,11,6,2] [] [] t180010 = true := by
  decide +kernel
def t180009 : CertTree := (.conflictDup 2 5 5 7)
theorem t180009_ok : checkTreeNode 11 72 12 [3,10,4,1,11,7,9,0,6,2] [] [] t180009 = true := by
  decide +kernel
def t180008 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180008_ok : checkTreeNode 11 72 12 [3,10,4,1,0,7,9,0,6,2] [11] [] t180008 = true := by
  decide +kernel
def t180007 : CertTree := (.conflictDup 4 6 7 10)
theorem t180007_ok : checkTreeNode 11 72 12 [3,0,4,1,11,8,6,10,7,2] [] [] t180007 = true := by
  decide +kernel
def t180006 : CertTree := (.conflictDup 0 4 7 10)
theorem t180006_ok : checkTreeNode 11 72 12 [3,11,4,1,0,8,6,10,7,2] [] [] t180006 = true := by
  decide +kernel
def t180005 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180005_ok : checkTreeNode 11 72 12 [3,0,4,1,0,8,6,10,7,2] [11] [] t180005 = true := by
  decide +kernel
def t180004 : CertTree := (.conflictDup 4 6 7 9)
theorem t180004_ok : checkTreeNode 11 72 12 [3,0,4,1,11,6,8,10,7,2] [] [] t180004 = true := by
  decide +kernel
def t180003 : CertTree := (.conflictDup 0 4 7 10)
theorem t180003_ok : checkTreeNode 11 72 12 [3,11,4,1,0,6,8,10,7,2] [] [] t180003 = true := by
  decide +kernel
def t180002 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180002_ok : checkTreeNode 11 72 12 [3,0,4,1,0,6,8,10,7,2] [11] [] t180002 = true := by
  decide +kernel
def t179910 : CertTree := (.conflictDup 0 2 7 9)
theorem t179910_ok : checkTreeNode 11 72 12 [6,7,0,1,8,10,4,11,2,3] [] [] t179910 = true := by
  decide +kernel
def t179909 : CertTree := (.conflictDup 1 3 4 6)
theorem t179909_ok : checkTreeNode 11 72 12 [6,7,11,1,8,10,4,0,2,3] [] [] t179909 = true := by
  decide +kernel
def t179908 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179908_ok : checkTreeNode 11 72 12 [6,7,0,1,8,10,4,0,2,3] [11] [] t179908 = true := by
  decide +kernel
def t179907 : CertTree := (.conflictDup 1 4 7 10)
theorem t179907_ok : checkTreeNode 11 72 12 [6,7,8,1,0,10,4,11,2,3] [] [] t179907 = true := by
  decide +kernel
def t179906 : CertTree := (.conflictDup 0 3 4 6)
theorem t179906_ok : checkTreeNode 11 72 12 [6,7,8,1,11,10,4,0,2,3] [] [] t179906 = true := by
  decide +kernel
def t179905 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179905_ok : checkTreeNode 11 72 12 [6,7,8,1,0,10,4,0,2,3] [11] [] t179905 = true := by
  decide +kernel
def t179904 : CertTree := (.advance 7 10 t205022)
theorem t179904_ok : checkTreeNode 11 72 12 [6,8,10,1,0,4,0,7,2,3] [] [] t179904 = true := by
  dsimp only [t179904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205022_ok]
  decide +kernel
def t179903 : CertTree := (.conflictDup 1 4 7 10)
theorem t179903_ok : checkTreeNode 11 72 12 [6,7,8,1,0,4,10,11,2,3] [] [] t179903 = true := by
  decide +kernel
def t179902 : CertTree := (.conflictDup 1 3 4 6)
theorem t179902_ok : checkTreeNode 11 72 12 [6,7,8,1,11,4,10,0,2,3] [] [] t179902 = true := by
  decide +kernel
def t179901 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179901_ok : checkTreeNode 11 72 12 [6,7,8,1,0,4,10,0,2,3] [11] [] t179901 = true := by
  decide +kernel
def t146315 : CertTree := (.conflictDup 5 7 7 10)
theorem t146315_ok : checkTreeNode 11 72 11 [3,0,4,1,0,10,7,9,6,2] [] [] t146315 = true := by
  decide +kernel
def t146314 : CertTree := (.conflictDup 2 5 7 9)
theorem t146314_ok : checkTreeNode 11 72 11 [3,0,4,1,10,0,7,9,6,2] [] [] t146314 = true := by
  decide +kernel
def t146313 : CertTree := (.conflictDup 0 3 7 10)
theorem t146313_ok : checkTreeNode 11 72 11 [3,10,4,1,0,0,7,9,6,2] [] [] t146313 = true := by
  decide +kernel
def t146312 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t146312_ok : checkTreeNode 11 72 11 [3,0,4,1,0,0,7,9,6,2] [10] [] t146312 = true := by
  decide +kernel
def t146311 : CertTree := (.conflictDup 5 7 7 9)
theorem t146311_ok : checkTreeNode 11 72 11 [3,0,4,1,0,9,7,10,6,2] [] [] t146311 = true := by
  decide +kernel
def t146310 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146310_ok : checkTreeNode 11 72 11 [3,0,4,1,10,9,7,0,6,2] [] [] t146310 = true := by
  decide +kernel
def t146309 : CertTree := (.branch false t180011 [(4,t180012),(7,t180013)])
theorem t146309_ok : checkTreeNode 11 72 11 [3,10,4,1,0,9,7,0,6,2] [] [] t146309 = true := by
  dsimp only [t146309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180011_ok,t180012_ok,t180013_ok]
  decide +kernel
def t146308 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146308_ok : checkTreeNode 11 72 11 [3,0,4,1,0,9,7,0,6,2] [10] [] t146308 = true := by
  decide +kernel
def t146307 : CertTree := (.conflictDup 5 7 7 10)
theorem t146307_ok : checkTreeNode 11 72 11 [3,0,4,1,0,7,10,9,6,2] [] [] t146307 = true := by
  decide +kernel
def t146306 : CertTree := (.conflictDup 4 6 7 10)
theorem t146306_ok : checkTreeNode 11 72 11 [3,0,4,1,10,7,0,9,6,2] [] [] t146306 = true := by
  decide +kernel
def t146305 : CertTree := (.conflictDup 0 3 7 10)
theorem t146305_ok : checkTreeNode 11 72 11 [3,10,4,1,0,7,0,9,6,2] [] [] t146305 = true := by
  decide +kernel
def t146304 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146304_ok : checkTreeNode 11 72 11 [3,0,4,1,0,7,0,9,6,2] [10] [] t146304 = true := by
  decide +kernel
def t146303 : CertTree := (.conflictDup 5 7 7 9)
theorem t146303_ok : checkTreeNode 11 72 11 [3,0,4,1,0,7,9,10,6,2] [] [] t146303 = true := by
  decide +kernel
def t146302 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146302_ok : checkTreeNode 11 72 11 [3,0,4,1,10,7,9,0,6,2] [] [] t146302 = true := by
  decide +kernel
def t146301 : CertTree := (.branch false t180008 [(4,t180009),(7,t180010)])
theorem t146301_ok : checkTreeNode 11 72 11 [3,10,4,1,0,7,9,0,6,2] [] [] t146301 = true := by
  dsimp only [t146301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180008_ok,t180009_ok,t180010_ok]
  decide +kernel
def t146300 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146300_ok : checkTreeNode 11 72 11 [3,0,4,1,0,7,9,0,6,2] [10] [] t146300 = true := by
  decide +kernel
def t146299 : CertTree := (.branch false t180005 [(1,t180006),(4,t180007)])
theorem t146299_ok : checkTreeNode 11 72 11 [3,0,4,1,0,8,6,10,7,2] [] [] t146299 = true := by
  dsimp only [t146299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180005_ok,t180006_ok,t180007_ok]
  decide +kernel
def t146298 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146298_ok : checkTreeNode 11 72 11 [3,0,4,1,10,8,6,0,7,2] [] [] t146298 = true := by
  decide +kernel
def t146297 : CertTree := (.conflictDup 1 3 5 7)
theorem t146297_ok : checkTreeNode 11 72 11 [3,10,4,1,0,8,6,0,7,2] [] [] t146297 = true := by
  decide +kernel
def t146296 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146296_ok : checkTreeNode 11 72 11 [3,0,4,1,0,8,6,0,7,2] [10] [] t146296 = true := by
  decide +kernel
def t146295 : CertTree := (.branch false t180002 [(1,t180003),(4,t180004)])
theorem t146295_ok : checkTreeNode 11 72 11 [3,0,4,1,0,6,8,10,7,2] [] [] t146295 = true := by
  dsimp only [t146295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180002_ok,t180003_ok,t180004_ok]
  decide +kernel
def t146294 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t146294_ok : checkTreeNode 11 72 11 [3,0,4,1,10,6,8,0,7,2] [] [] t146294 = true := by
  decide +kernel
def t146293 : CertTree := (.conflictDup 1 3 5 7)
theorem t146293_ok : checkTreeNode 11 72 11 [3,10,4,1,0,6,8,0,7,2] [] [] t146293 = true := by
  decide +kernel
def t146292 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146292_ok : checkTreeNode 11 72 11 [3,0,4,1,0,6,8,0,7,2] [10] [] t146292 = true := by
  decide +kernel
def t146195 : CertTree := (.dual 2 [(1,p 0x731820c6)] [])
theorem t146195_ok : checkTreeNode 11 72 11 [6,7,0,1,8,0,4,10,2,3] [] [] t146195 = true := by
  decide +kernel
def t146194 : CertTree := (.branch false t179908 [(2,t179909),(7,t179910)])
theorem t146194_ok : checkTreeNode 11 72 11 [6,7,0,1,8,10,4,0,2,3] [] [] t146194 = true := by
  dsimp only [t146194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179908_ok,t179909_ok,t179910_ok]
  decide +kernel
def t146193 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146193_ok : checkTreeNode 11 72 11 [6,7,10,1,8,0,4,0,2,3] [] [] t146193 = true := by
  decide +kernel
def t146192 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t146192_ok : checkTreeNode 11 72 11 [6,7,0,1,8,0,4,0,2,3] [10] [] t146192 = true := by
  decide +kernel
def t146191 : CertTree := (.conflictDup 1 3 7 10)
theorem t146191_ok : checkTreeNode 11 72 11 [6,7,8,1,0,0,4,10,2,3] [] [] t146191 = true := by
  decide +kernel
def t146190 : CertTree := (.branch false t179905 [(4,t179906),(7,t179907)])
theorem t146190_ok : checkTreeNode 11 72 11 [6,7,8,1,0,10,4,0,2,3] [] [] t146190 = true := by
  dsimp only [t146190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179905_ok,t179906_ok,t179907_ok]
  decide +kernel
def t146189 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146189_ok : checkTreeNode 11 72 11 [6,7,8,1,10,0,4,0,2,3] [] [] t146189 = true := by
  decide +kernel
def t146188 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146188_ok : checkTreeNode 11 72 11 [6,7,8,1,0,0,4,0,2,3] [10] [] t146188 = true := by
  decide +kernel
def t146187 : CertTree := (.conflictDup 0 2 5 7)
theorem t146187_ok : checkTreeNode 11 72 11 [6,8,0,1,0,4,10,7,2,3] [] [] t146187 = true := by
  decide +kernel
def t146186 : CertTree := (.conflictDup 0 2 4 6)
theorem t146186_ok : checkTreeNode 11 72 11 [6,8,0,1,10,4,0,7,2,3] [] [] t146186 = true := by
  decide +kernel
def t146185 : CertTree := (.advance 2 4 t179904)
theorem t146185_ok : checkTreeNode 11 72 11 [6,8,10,1,0,4,0,7,2,3] [] [] t146185 = true := by
  dsimp only [t146185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179904_ok]
  decide +kernel
def t146184 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146184_ok : checkTreeNode 11 72 11 [6,8,0,1,0,4,0,7,2,3] [10] [] t146184 = true := by
  decide +kernel
def t146183 : CertTree := (.conflictDup 0 2 7 10)
theorem t146183_ok : checkTreeNode 11 72 11 [6,9,7,1,0,4,0,10,2,3] [] [] t146183 = true := by
  decide +kernel
def t146182 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t146182_ok : checkTreeNode 11 72 11 [6,9,7,1,0,4,10,0,2,3] [] [] t146182 = true := by
  decide +kernel
def t146181 : CertTree := (.conflictDup 0 2 3 6)
theorem t146181_ok : checkTreeNode 11 72 11 [6,9,7,1,10,4,0,0,2,3] [] [] t146181 = true := by
  decide +kernel
def t146180 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146180_ok : checkTreeNode 11 72 11 [6,9,7,1,0,4,0,0,2,3] [10] [] t146180 = true := by
  decide +kernel
def t146179 : CertTree := (.conflictDup 1 3 7 10)
theorem t146179_ok : checkTreeNode 11 72 11 [6,7,8,1,0,4,0,10,2,3] [] [] t146179 = true := by
  decide +kernel
def t146178 : CertTree := (.branch false t179901 [(4,t179902),(7,t179903)])
theorem t146178_ok : checkTreeNode 11 72 11 [6,7,8,1,0,4,10,0,2,3] [] [] t146178 = true := by
  dsimp only [t146178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179901_ok,t179902_ok,t179903_ok]
  decide +kernel
def t146177 : CertTree := (.conflictDup 1 3 3 6)
theorem t146177_ok : checkTreeNode 11 72 11 [6,7,8,1,10,4,0,0,2,3] [] [] t146177 = true := by
  decide +kernel
def t146176 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146176_ok : checkTreeNode 11 72 11 [6,7,8,1,0,4,0,0,2,3] [10] [] t146176 = true := by
  decide +kernel
def t107147 : CertTree := (.branch false t146312 [(1,t146313),(4,t146314),(5,t146315)])
theorem t107147_ok : checkTreeNode 11 72 10 [3,0,4,1,0,0,7,9,6,2] [] [] t107147 = true := by
  dsimp only [t107147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146312_ok,t146313_ok,t146314_ok,t146315_ok]
  decide +kernel
def t107146 : CertTree := (.branch false t146308 [(1,t146309),(4,t146310),(7,t146311)])
theorem t107146_ok : checkTreeNode 11 72 10 [3,0,4,1,0,9,7,0,6,2] [] [] t107146 = true := by
  dsimp only [t107146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146308_ok,t146309_ok,t146310_ok,t146311_ok]
  decide +kernel
def t107145 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t107145_ok : checkTreeNode 11 72 10 [3,0,4,1,9,0,7,0,6,2] [] [] t107145 = true := by
  decide +kernel
def t107144 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946)] [])
theorem t107144_ok : checkTreeNode 11 72 10 [3,9,4,1,0,0,7,0,6,2] [] [] t107144 = true := by
  decide +kernel
def t107143 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t107143_ok : checkTreeNode 11 72 10 [3,0,4,1,0,0,7,0,6,2] [9] [] t107143 = true := by
  decide +kernel
def t107142 : CertTree := (.branch false t146304 [(1,t146305),(4,t146306),(6,t146307)])
theorem t107142_ok : checkTreeNode 11 72 10 [3,0,4,1,0,7,0,9,6,2] [] [] t107142 = true := by
  dsimp only [t107142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146304_ok,t146305_ok,t146306_ok,t146307_ok]
  decide +kernel
def t107141 : CertTree := (.branch false t146300 [(1,t146301),(4,t146302),(7,t146303)])
theorem t107141_ok : checkTreeNode 11 72 10 [3,0,4,1,0,7,9,0,6,2] [] [] t107141 = true := by
  dsimp only [t107141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146300_ok,t146301_ok,t146302_ok,t146303_ok]
  decide +kernel
def t107140 : CertTree := (.dual 33 [(1,p 0x1554839839ca1ce4162882),(2,p 0x1554839839ca1ce4162082),(1,p 0x1554739839ca1ce4162082),(2,p 0x151ce70a1082)] [])
theorem t107140_ok : checkTreeNode 11 72 10 [3,0,4,1,9,7,0,0,6,2] [] [] t107140 = true := by
  decide +kernel
def t107139 : CertTree := (.dual 5 [(1,p 0xaa639cc3462902946)] [])
theorem t107139_ok : checkTreeNode 11 72 10 [3,9,4,1,0,7,0,0,6,2] [] [] t107139 = true := by
  decide +kernel
def t107138 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107138_ok : checkTreeNode 11 72 10 [3,0,4,1,0,7,0,0,6,2] [9] [] t107138 = true := by
  decide +kernel
def t107137 : CertTree := (.branch false t146296 [(1,t146297),(4,t146298),(7,t146299)])
theorem t107137_ok : checkTreeNode 11 72 10 [3,0,4,1,0,8,6,0,7,2] [] [] t107137 = true := by
  dsimp only [t107137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146296_ok,t146297_ok,t146298_ok,t146299_ok]
  decide +kernel
def t107136 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t107136_ok : checkTreeNode 11 72 10 [3,0,4,1,0,7,6,9,8,2] [] [] t107136 = true := by
  decide +kernel
def t107135 : CertTree := (.conflictDup 3 5 8 10)
theorem t107135_ok : checkTreeNode 11 72 10 [3,0,4,1,9,7,6,0,8,2] [] [] t107135 = true := by
  decide +kernel
def t107134 : CertTree := (.conflictDup 1 3 5 7)
theorem t107134_ok : checkTreeNode 11 72 10 [3,9,4,1,0,7,6,0,8,2] [] [] t107134 = true := by
  decide +kernel
def t107133 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t107133_ok : checkTreeNode 11 72 10 [3,0,4,1,0,7,6,0,8,2] [9] [] t107133 = true := by
  decide +kernel
def t107132 : CertTree := (.branch false t146292 [(1,t146293),(4,t146294),(7,t146295)])
theorem t107132_ok : checkTreeNode 11 72 10 [3,0,4,1,0,6,8,0,7,2] [] [] t107132 = true := by
  dsimp only [t107132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146292_ok,t146293_ok,t146294_ok,t146295_ok]
  decide +kernel
def t107131 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t107131_ok : checkTreeNode 11 72 10 [3,0,4,1,0,6,7,9,8,2] [] [] t107131 = true := by
  decide +kernel
def t107130 : CertTree := (.conflictDup 3 5 8 10)
theorem t107130_ok : checkTreeNode 11 72 10 [3,0,4,1,9,6,7,0,8,2] [] [] t107130 = true := by
  decide +kernel
def t107129 : CertTree := (.conflictDup 1 3 5 7)
theorem t107129_ok : checkTreeNode 11 72 10 [3,9,4,1,0,6,7,0,8,2] [] [] t107129 = true := by
  decide +kernel
def t107128 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t107128_ok : checkTreeNode 11 72 10 [3,0,4,1,0,6,7,0,8,2] [9] [] t107128 = true := by
  decide +kernel
def t107038 : CertTree := (.branch false t146192 [(2,t146193),(5,t146194),(7,t146195)])
theorem t107038_ok : checkTreeNode 11 72 10 [6,7,0,1,8,0,4,0,2,3] [] [] t107038 = true := by
  dsimp only [t107038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146192_ok,t146193_ok,t146194_ok,t146195_ok]
  decide +kernel
def t107037 : CertTree := (.branch false t146188 [(4,t146189),(5,t146190),(7,t146191)])
theorem t107037_ok : checkTreeNode 11 72 10 [6,7,8,1,0,0,4,0,2,3] [] [] t107037 = true := by
  dsimp only [t107037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146188_ok,t146189_ok,t146190_ok,t146191_ok]
  decide +kernel
def t107036 : CertTree := (.branch false t146184 [(2,t146185),(4,t146186),(6,t146187)])
theorem t107036_ok : checkTreeNode 11 72 10 [6,8,0,1,0,4,0,7,2,3] [] [] t107036 = true := by
  dsimp only [t107036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146184_ok,t146185_ok,t146186_ok,t146187_ok]
  decide +kernel
def t107035 : CertTree := (.dual 10002 [(833,p 0x1528e61a314818a3122082),(834,p 0x131ce61a314818a3122082)] [])
theorem t107035_ok : checkTreeNode 11 72 10 [6,0,7,1,0,4,0,9,2,3] [] [] t107035 = true := by
  decide +kernel
def t107034 : CertTree := (.dual 9999 [(222,p 0x2a520e29061e39481ca31a3082),(889,p 0x2a520e29061e394818a3122082)] [])
theorem t107034_ok : checkTreeNode 11 72 10 [6,0,7,1,0,4,9,0,2,3] [] [] t107034 = true := by
  decide +kernel
def t107033 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107033_ok : checkTreeNode 11 72 10 [6,0,7,1,9,4,0,0,2,3] [] [] t107033 = true := by
  decide +kernel
def t107032 : CertTree := (.branch false t146180 [(4,t146181),(6,t146182),(7,t146183)])
theorem t107032_ok : checkTreeNode 11 72 10 [6,9,7,1,0,4,0,0,2,3] [] [] t107032 = true := by
  dsimp only [t107032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146180_ok,t146181_ok,t146182_ok,t146183_ok]
  decide +kernel
def t107031 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107031_ok : checkTreeNode 11 72 10 [6,0,7,1,0,4,0,0,2,3] [9] [] t107031 = true := by
  decide +kernel
def t107030 : CertTree := (.branch false t146176 [(4,t146177),(6,t146178),(7,t146179)])
theorem t107030_ok : checkTreeNode 11 72 10 [6,7,8,1,0,4,0,0,2,3] [] [] t107030 = true := by
  dsimp only [t107030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146176_ok,t146177_ok,t146178_ok,t146179_ok]
  decide +kernel
def t67743 : CertTree := (.branch false t107143 [(1,t107144),(4,t107145),(5,t107146),(7,t107147)])
theorem t67743_ok : checkTreeNode 11 72 9 [3,0,4,1,0,0,7,0,6,2] [] [] t67743 = true := by
  dsimp only [t67743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107143_ok,t107144_ok,t107145_ok,t107146_ok,t107147_ok]
  decide +kernel
def t67742 : CertTree := (.branch false t107138 [(1,t107139),(4,t107140),(6,t107141),(7,t107142)])
theorem t67742_ok : checkTreeNode 11 72 9 [3,0,4,1,0,7,0,0,6,2] [] [] t67742 = true := by
  dsimp only [t67742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107138_ok,t107139_ok,t107140_ok,t107141_ok,t107142_ok]
  decide +kernel
def t67741 : CertTree := (.dual 10000 [(263,p 0xaa241481ca3162882),(1316,p 0x89a314814a3122082)] [])
theorem t67741_ok : checkTreeNode 11 72 9 [3,0,4,1,0,0,6,8,7,2] [] [] t67741 = true := by
  decide +kernel
def t67740 : CertTree := (.advance 8 10 t107137)
theorem t67740_ok : checkTreeNode 11 72 9 [3,0,4,1,0,8,6,0,7,2] [] [] t67740 = true := by
  dsimp only [t67740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107137_ok]
  decide +kernel
def t67739 : CertTree := (.conflictDup 3 5 8 10)
theorem t67739_ok : checkTreeNode 11 72 9 [3,0,4,1,8,0,6,0,7,2] [] [] t67739 = true := by
  decide +kernel
def t67738 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946),(1,p 0x318c)] [])
theorem t67738_ok : checkTreeNode 11 72 9 [3,8,4,1,0,0,6,0,7,2] [] [] t67738 = true := by
  decide +kernel
def t67737 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67737_ok : checkTreeNode 11 72 9 [3,0,4,1,0,0,6,0,7,2] [8] [] t67737 = true := by
  decide +kernel
def t67736 : CertTree := (.branch false t107133 [(1,t107134),(4,t107135),(7,t107136)])
theorem t67736_ok : checkTreeNode 11 72 9 [3,0,4,1,0,7,6,0,8,2] [] [] t67736 = true := by
  dsimp only [t67736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107133_ok,t107134_ok,t107135_ok,t107136_ok]
  decide +kernel
def t67735 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e25261e394818a3122082),(833,p 0x2a525029271a314814a3122082),(278,p 0x1529281a314814a3122082)] [])
theorem t67735_ok : checkTreeNode 11 72 9 [3,0,4,1,0,7,6,8,0,2] [] [] t67735 = true := by
  decide +kernel
def t67734 : CertTree := (.conflictDup 2 5 5 7)
theorem t67734_ok : checkTreeNode 11 72 9 [3,0,4,1,8,7,6,0,0,2] [] [] t67734 = true := by
  decide +kernel
def t67733 : CertTree := (.conflictDup 1 4 5 7)
theorem t67733_ok : checkTreeNode 11 72 9 [3,8,4,1,0,7,6,0,0,2] [] [] t67733 = true := by
  decide +kernel
def t67732 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t67732_ok : checkTreeNode 11 72 9 [3,0,4,1,0,7,6,0,0,2] [8] [] t67732 = true := by
  decide +kernel
def t67731 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t67731_ok : checkTreeNode 11 72 9 [3,0,4,1,0,6,0,8,7,2] [] [] t67731 = true := by
  decide +kernel
def t67730 : CertTree := (.advance 8 10 t107132)
theorem t67730_ok : checkTreeNode 11 72 9 [3,0,4,1,0,6,8,0,7,2] [] [] t67730 = true := by
  dsimp only [t67730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107132_ok]
  decide +kernel
def t67729 : CertTree := (.conflictDup 3 5 8 10)
theorem t67729_ok : checkTreeNode 11 72 9 [3,0,4,1,8,6,0,0,7,2] [] [] t67729 = true := by
  decide +kernel
def t67728 : CertTree := (.dual 5 [(1,p 0xaa639cc3462902946),(1,p 0x39ce)] [])
theorem t67728_ok : checkTreeNode 11 72 9 [3,8,4,1,0,6,0,0,7,2] [] [] t67728 = true := by
  decide +kernel
def t67727 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67727_ok : checkTreeNode 11 72 9 [3,0,4,1,0,6,0,0,7,2] [8] [] t67727 = true := by
  decide +kernel
def t67726 : CertTree := (.branch false t107128 [(1,t107129),(4,t107130),(7,t107131)])
theorem t67726_ok : checkTreeNode 11 72 9 [3,0,4,1,0,6,7,0,8,2] [] [] t67726 = true := by
  dsimp only [t67726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107128_ok,t107129_ok,t107130_ok,t107131_ok]
  decide +kernel
def t67725 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e25261e394818a3122082),(833,p 0x2a525029271a314814a3122082),(278,p 0x1529281a314814a3122082)] [])
theorem t67725_ok : checkTreeNode 11 72 9 [3,0,4,1,0,6,7,8,0,2] [] [] t67725 = true := by
  decide +kernel
def t67724 : CertTree := (.conflictDup 2 5 5 7)
theorem t67724_ok : checkTreeNode 11 72 9 [3,0,4,1,8,6,7,0,0,2] [] [] t67724 = true := by
  decide +kernel
def t67723 : CertTree := (.conflictDup 1 4 5 7)
theorem t67723_ok : checkTreeNode 11 72 9 [3,8,4,1,0,6,7,0,0,2] [] [] t67723 = true := by
  decide +kernel
def t67722 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t67722_ok : checkTreeNode 11 72 9 [3,0,4,1,0,6,7,0,0,2] [8] [] t67722 = true := by
  decide +kernel
def t67682 : CertTree := (.conflictDup 0 2 7 10)
theorem t67682_ok : checkTreeNode 11 72 9 [6,7,0,1,0,0,4,8,2,3] [] [] t67682 = true := by
  decide +kernel
def t67681 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67681_ok : checkTreeNode 11 72 9 [6,7,0,1,0,8,4,0,2,3] [] [] t67681 = true := by
  decide +kernel
def t67680 : CertTree := (.advance 3 5 t107038)
theorem t67680_ok : checkTreeNode 11 72 9 [6,7,0,1,8,0,4,0,2,3] [] [] t67680 = true := by
  dsimp only [t67680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107038_ok]
  decide +kernel
def t67679 : CertTree := (.advance 2 4 t107037)
theorem t67679_ok : checkTreeNode 11 72 9 [6,7,8,1,0,0,4,0,2,3] [] [] t67679 = true := by
  dsimp only [t67679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107037_ok]
  decide +kernel
def t67678 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67678_ok : checkTreeNode 11 72 9 [6,7,0,1,0,0,4,0,2,3] [8] [] t67678 = true := by
  decide +kernel
def t67677 : CertTree := (.conflictDup 0 2 7 10)
theorem t67677_ok : checkTreeNode 11 72 9 [7,6,0,1,0,4,0,8,2,3] [] [] t67677 = true := by
  decide +kernel
def t67676 : CertTree := (.dual 9999 [(833,p 0x2a520e29061e394834618820c2),(278,p 0x2a520e29061e394824418820c2)] [])
theorem t67676_ok : checkTreeNode 11 72 9 [7,6,0,1,0,4,8,0,2,3] [] [] t67676 = true := by
  decide +kernel
def t67675 : CertTree := (.conflictDup 0 2 3 6)
theorem t67675_ok : checkTreeNode 11 72 9 [7,6,0,1,8,4,0,0,2,3] [] [] t67675 = true := by
  decide +kernel
def t67674 : CertTree := (.dual 13 [(1,p 0x1554a39878e520628c2944),(1,p 0x5511ce61a3148)] [])
theorem t67674_ok : checkTreeNode 11 72 9 [7,6,8,1,0,4,0,0,2,3] [] [] t67674 = true := by
  decide +kernel
def t67673 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67673_ok : checkTreeNode 11 72 9 [7,6,0,1,0,4,0,0,2,3] [8] [] t67673 = true := by
  decide +kernel
def t67672 : CertTree := (.conflictDup 5 7 7 10)
theorem t67672_ok : checkTreeNode 11 72 9 [6,0,0,1,0,4,8,7,2,3] [] [] t67672 = true := by
  decide +kernel
def t67671 : CertTree := (.conflictDup 4 6 7 10)
theorem t67671_ok : checkTreeNode 11 72 9 [6,0,0,1,8,4,0,7,2,3] [] [] t67671 = true := by
  decide +kernel
def t67670 : CertTree := (.conflictDup 2 4 7 9)
theorem t67670_ok : checkTreeNode 11 72 9 [6,0,8,1,0,4,0,7,2,3] [] [] t67670 = true := by
  decide +kernel
def t67669 : CertTree := (.advance 7 9 t107036)
theorem t67669_ok : checkTreeNode 11 72 9 [6,8,0,1,0,4,0,7,2,3] [] [] t67669 = true := by
  dsimp only [t67669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107036_ok]
  decide +kernel
def t67668 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67668_ok : checkTreeNode 11 72 9 [6,0,0,1,0,4,0,7,2,3] [8] [] t67668 = true := by
  decide +kernel
def t67667 : CertTree := (.branch false t107031 [(1,t107032),(4,t107033),(6,t107034),(7,t107035)])
theorem t67667_ok : checkTreeNode 11 72 9 [6,0,7,1,0,4,0,0,2,3] [] [] t67667 = true := by
  dsimp only [t67667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107031_ok,t107032_ok,t107033_ok,t107034_ok,t107035_ok]
  decide +kernel
def t67666 : CertTree := (.conflictDup 0 2 7 10)
theorem t67666_ok : checkTreeNode 11 72 9 [6,7,0,1,0,4,0,8,2,3] [] [] t67666 = true := by
  decide +kernel
def t67665 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67665_ok : checkTreeNode 11 72 9 [6,7,0,1,0,4,8,0,2,3] [] [] t67665 = true := by
  decide +kernel
def t67664 : CertTree := (.conflictDup 0 2 3 6)
theorem t67664_ok : checkTreeNode 11 72 9 [6,7,0,1,8,4,0,0,2,3] [] [] t67664 = true := by
  decide +kernel
def t67663 : CertTree := (.advance 2 4 t107030)
theorem t67663_ok : checkTreeNode 11 72 9 [6,7,8,1,0,4,0,0,2,3] [] [] t67663 = true := by
  dsimp only [t67663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107030_ok]
  decide +kernel
def t67662 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67662_ok : checkTreeNode 11 72 9 [6,7,0,1,0,4,0,0,2,3] [8] [] t67662 = true := by
  decide +kernel
def t36228 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t36228_ok : checkTreeNode 11 72 8 [3,0,4,1,0,0,0,7,6,2] [] [] t36228 = true := by
  decide +kernel
def t36227 : CertTree := (.advance 8 10 t67743)
theorem t36227_ok : checkTreeNode 11 72 8 [3,0,4,1,0,0,7,0,6,2] [] [] t36227 = true := by
  dsimp only [t36227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67743_ok]
  decide +kernel
def t36226 : CertTree := (.advance 8 10 t67742)
theorem t36226_ok : checkTreeNode 11 72 8 [3,0,4,1,0,7,0,0,6,2] [] [] t36226 = true := by
  dsimp only [t36226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67742_ok]
  decide +kernel
def t36225 : CertTree := (.conflictDup 3 5 8 10)
theorem t36225_ok : checkTreeNode 11 72 8 [3,0,4,1,7,0,0,0,6,2] [] [] t36225 = true := by
  decide +kernel
def t36224 : CertTree := (.dual 3 [(1,p 0xa9e79a2948)] [])
theorem t36224_ok : checkTreeNode 11 72 8 [3,7,4,1,0,0,0,0,6,2] [] [] t36224 = true := by
  decide +kernel
def t36223 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36223_ok : checkTreeNode 11 72 8 [3,0,4,1,0,0,0,0,6,2] [7] [] t36223 = true := by
  decide +kernel
def t36222 : CertTree := (.branch false t67737 [(1,t67738),(4,t67739),(5,t67740),(7,t67741)])
theorem t36222_ok : checkTreeNode 11 72 8 [3,0,4,1,0,0,6,0,7,2] [] [] t36222 = true := by
  dsimp only [t36222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67737_ok,t67738_ok,t67739_ok,t67740_ok,t67741_ok]
  decide +kernel
def t36221 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t36221_ok : checkTreeNode 11 72 8 [3,0,4,1,0,0,6,7,0,2] [] [] t36221 = true := by
  decide +kernel
def t36220 : CertTree := (.branch false t67732 [(1,t67733),(4,t67734),(7,t67735),(8,t67736)])
theorem t36220_ok : checkTreeNode 11 72 8 [3,0,4,1,0,7,6,0,0,2] [] [] t36220 = true := by
  dsimp only [t36220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67732_ok,t67733_ok,t67734_ok,t67735_ok,t67736_ok]
  decide +kernel
def t36219 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t36219_ok : checkTreeNode 11 72 8 [3,0,4,1,7,0,6,0,0,2] [] [] t36219 = true := by
  decide +kernel
def t36218 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t36218_ok : checkTreeNode 11 72 8 [3,7,4,1,0,0,6,0,0,2] [] [] t36218 = true := by
  decide +kernel
def t36217 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t36217_ok : checkTreeNode 11 72 8 [3,0,4,1,0,0,6,0,0,2] [7] [] t36217 = true := by
  decide +kernel
def t36216 : CertTree := (.branch false t67727 [(1,t67728),(4,t67729),(6,t67730),(7,t67731)])
theorem t36216_ok : checkTreeNode 11 72 8 [3,0,4,1,0,6,0,0,7,2] [] [] t36216 = true := by
  dsimp only [t36216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67727_ok,t67728_ok,t67729_ok,t67730_ok,t67731_ok]
  decide +kernel
def t36215 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t36215_ok : checkTreeNode 11 72 8 [3,0,4,1,0,6,0,7,0,2] [] [] t36215 = true := by
  decide +kernel
def t36214 : CertTree := (.branch false t67722 [(1,t67723),(4,t67724),(7,t67725),(8,t67726)])
theorem t36214_ok : checkTreeNode 11 72 8 [3,0,4,1,0,6,7,0,0,2] [] [] t36214 = true := by
  dsimp only [t36214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67722_ok,t67723_ok,t67724_ok,t67725_ok,t67726_ok]
  decide +kernel
def t36213 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t36213_ok : checkTreeNode 11 72 8 [3,0,4,1,7,6,0,0,0,2] [] [] t36213 = true := by
  decide +kernel
def t36212 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t36212_ok : checkTreeNode 11 72 8 [3,7,4,1,0,6,0,0,0,2] [] [] t36212 = true := by
  decide +kernel
def t36211 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t36211_ok : checkTreeNode 11 72 8 [3,0,4,1,0,6,0,0,0,2] [7] [] t36211 = true := by
  decide +kernel
def t36200 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36200_ok : checkTreeNode 11 72 8 [6,0,0,1,0,0,4,7,2,3] [] [] t36200 = true := by
  decide +kernel
def t36199 : CertTree := (.dual 9999 [(222,p 0x54a41c520c3c729079a3082),(889,p 0x54a41c520c3c72906922082)] [])
theorem t36199_ok : checkTreeNode 11 72 8 [6,0,0,1,0,7,4,0,2,3] [] [] t36199 = true := by
  decide +kernel
def t36198 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t36198_ok : checkTreeNode 11 72 8 [6,0,0,1,7,0,4,0,2,3] [] [] t36198 = true := by
  decide +kernel
def t36197 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t36197_ok : checkTreeNode 11 72 8 [6,0,7,1,0,0,4,0,2,3] [] [] t36197 = true := by
  decide +kernel
def t36196 : CertTree := (.branch false t67678 [(2,t67679),(4,t67680),(5,t67681),(7,t67682)])
theorem t36196_ok : checkTreeNode 11 72 8 [6,7,0,1,0,0,4,0,2,3] [] [] t36196 = true := by
  dsimp only [t36196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67678_ok,t67679_ok,t67680_ok,t67681_ok,t67682_ok]
  decide +kernel
def t36195 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36195_ok : checkTreeNode 11 72 8 [6,0,0,1,0,0,4,0,2,3] [7] [] t36195 = true := by
  decide +kernel
def t36194 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105)] [])
theorem t36194_ok : checkTreeNode 11 72 8 [0,6,0,1,0,4,0,7,2,3] [] [] t36194 = true := by
  decide +kernel
def t36193 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t36193_ok : checkTreeNode 11 72 8 [0,6,0,1,0,4,7,0,2,3] [] [] t36193 = true := by
  decide +kernel
def t36192 : CertTree := (.dual 4999 [(441,p 0x55528e610728739068a310b),(147,p 0x54739c4883105),(74,p 0x128403),(2426,p 0x3)] [])
theorem t36192_ok : checkTreeNode 11 72 8 [0,6,0,1,7,4,0,0,2,3] [] [] t36192 = true := by
  decide +kernel
def t36191 : CertTree := (.dual 9999 [(833,p 0x55524e61e314818a30a5109),(417,p 0x2a990730d18a40c5189),(208,p 0x2a88e730d14a40a5189),(625,p 0xe7383),(3542,p 0x3)] [])
theorem t36191_ok : checkTreeNode 11 72 8 [0,6,7,1,0,4,0,0,2,3] [] [] t36191 = true := by
  decide +kernel
def t36190 : CertTree := (.branch false t67673 [(2,t67674),(4,t67675),(6,t67676),(7,t67677)])
theorem t36190_ok : checkTreeNode 11 72 8 [7,6,0,1,0,4,0,0,2,3] [] [] t36190 = true := by
  dsimp only [t36190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67673_ok,t67674_ok,t67675_ok,t67676_ok,t67677_ok]
  decide +kernel
def t36189 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36189_ok : checkTreeNode 11 72 8 [0,6,0,1,0,4,0,0,2,3] [7] [] t36189 = true := by
  decide +kernel
def t36188 : CertTree := (.branch false t67668 [(1,t67669),(2,t67670),(4,t67671),(6,t67672)])
theorem t36188_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,0,7,2,3] [] [] t36188 = true := by
  dsimp only [t36188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67668_ok,t67669_ok,t67670_ok,t67671_ok,t67672_ok]
  decide +kernel
def t36187 : CertTree := (.dual 9999 [(222,p 0x54a41c520c3c729079a3082),(889,p 0x54a41c520c3c72906922082)] [])
theorem t36187_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,7,0,2,3] [] [] t36187 = true := by
  decide +kernel
def t36186 : CertTree := (.dual 9998 [(526,p 0x55528e612728939079a3082),(351,p 0x153c73985921082),(702,p 0x153c739848a1082),(1930,p 0x1084)] [])
theorem t36186_ok : checkTreeNode 11 72 8 [6,0,0,1,7,4,0,0,2,3] [] [] t36186 = true := by
  decide +kernel
def t36185 : CertTree := (.advance 2 4 t67667)
theorem t36185_ok : checkTreeNode 11 72 8 [6,0,7,1,0,4,0,0,2,3] [] [] t36185 = true := by
  dsimp only [t36185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67667_ok]
  decide +kernel
def t36184 : CertTree := (.branch false t67662 [(2,t67663),(4,t67664),(6,t67665),(7,t67666)])
theorem t36184_ok : checkTreeNode 11 72 8 [6,7,0,1,0,4,0,0,2,3] [] [] t36184 = true := by
  dsimp only [t36184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67662_ok,t67663_ok,t67664_ok,t67665_ok,t67666_ok]
  decide +kernel
def t36183 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36183_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,0,0,2,3] [7] [] t36183 = true := by
  decide +kernel
def t16741 : CertTree := (.branch false t36223 [(1,t36224),(4,t36225),(5,t36226),(6,t36227),(7,t36228)])
theorem t16741_ok : checkTreeNode 11 72 7 [3,0,4,1,0,0,0,0,6,2] [] [] t16741 = true := by
  dsimp only [t16741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36223_ok,t36224_ok,t36225_ok,t36226_ok,t36227_ok,t36228_ok]
  decide +kernel
def t16740 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t16740_ok : checkTreeNode 11 72 7 [3,0,4,1,0,0,0,6,0,2] [] [] t16740 = true := by
  decide +kernel
def t16739 : CertTree := (.branch false t36217 [(1,t36218),(4,t36219),(5,t36220),(7,t36221),(8,t36222)])
theorem t16739_ok : checkTreeNode 11 72 7 [3,0,4,1,0,0,6,0,0,2] [] [] t16739 = true := by
  dsimp only [t16739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36217_ok,t36218_ok,t36219_ok,t36220_ok,t36221_ok,t36222_ok]
  decide +kernel
def t16738 : CertTree := (.branch false t36211 [(1,t36212),(4,t36213),(6,t36214),(7,t36215),(8,t36216)])
theorem t16738_ok : checkTreeNode 11 72 7 [3,0,4,1,0,6,0,0,0,2] [] [] t16738 = true := by
  dsimp only [t16738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36211_ok,t36212_ok,t36213_ok,t36214_ok,t36215_ok,t36216_ok]
  decide +kernel
def t16737 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t16737_ok : checkTreeNode 11 72 7 [3,0,4,1,6,0,0,0,0,2] [] [] t16737 = true := by
  decide +kernel
def t16736 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t16736_ok : checkTreeNode 11 72 7 [3,6,4,1,0,0,0,0,0,2] [] [] t16736 = true := by
  decide +kernel
def t16735 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t16735_ok : checkTreeNode 11 72 7 [3,0,4,1,0,0,0,0,0,2] [6] [] t16735 = true := by
  decide +kernel
def t16715 : CertTree := (.dual 30 [(1,p 0x2a88e520d2cb),(2,p 0x2278c520b249),(2,p 0x1e68a52071c7),(1,p 0x1a294a145),(9,p 0x3)] [])
theorem t16715_ok : checkTreeNode 11 72 7 [0,0,0,1,0,0,4,6,2,3] [] [] t16715 = true := by
  decide +kernel
def t16714 : CertTree := (.dual 9999 [(667,p 0xa94838941878e520b2c9),(666,p 0xa94838841878e520b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t16714_ok : checkTreeNode 11 72 7 [0,0,0,1,0,6,4,0,2,3] [] [] t16714 = true := by
  decide +kernel
def t16713 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t16713_ok : checkTreeNode 11 72 7 [0,0,0,1,6,0,4,0,2,3] [] [] t16713 = true := by
  decide +kernel
def t16712 : CertTree := (.dual 9999 [(667,p 0xa9483933c729029462c9),(666,p 0xa9483913c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t16712_ok : checkTreeNode 11 72 7 [0,0,6,1,0,0,4,0,2,3] [] [] t16712 = true := by
  decide +kernel
def t16711 : CertTree := (.dual 9999 [(667,p 0xa9483933c729058a3109),(666,p 0xa9483913c72905883109),(4667,p 0x3)] [])
theorem t16711_ok : checkTreeNode 11 72 7 [0,6,0,1,0,0,4,0,2,3] [] [] t16711 = true := by
  decide +kernel
def t16710 : CertTree := (.branch false t36195 [(1,t36196),(2,t36197),(4,t36198),(5,t36199),(7,t36200)])
theorem t16710_ok : checkTreeNode 11 72 7 [6,0,0,1,0,0,4,0,2,3] [] [] t16710 = true := by
  dsimp only [t16710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36195_ok,t36196_ok,t36197_ok,t36198_ok,t36199_ok,t36200_ok]
  decide +kernel
def t16709 : CertTree := (.dual 30 [(1,p 0x1529072a88e520d2cb),(2,p 0x1529072278c520b249),(2,p 0x29081e68a52071c7),(1,p 0x1a294a145),(9,p 0x3)] [])
theorem t16709_ok : checkTreeNode 11 72 7 [0,0,0,1,0,0,4,0,2,3] [6] [] t16709 = true := by
  decide +kernel
def t16708 : CertTree := (.dual 5001 [(484,p 0x54a39878e520d2c9),(161,p 0x739c68c5209245),(968,p 0x143)] [])
theorem t16708_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,0,6,2,3] [] [] t16708 = true := by
  decide +kernel
def t16707 : CertTree := (.dual 9999 [(667,p 0xa94838941878e520b2c9),(666,p 0xa94838841878e520b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t16707_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,6,0,2,3] [] [] t16707 = true := by
  decide +kernel
def t16706 : CertTree := (.dual 50 [(2,p 0xaaa51cc24e512720d34b),(1,p 0xaaa41cc1ce50e720d2cb),(2,p 0xaaa39cc1ce50e720b2cb),(5,p 0x4210143),(3,p 0x143),(17,p 0x3)] [])
theorem t16706_ok : checkTreeNode 11 72 7 [0,0,0,1,6,4,0,0,2,3] [] [] t16706 = true := by
  decide +kernel
def t16705 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t16705_ok : checkTreeNode 11 72 7 [0,0,6,1,0,4,0,0,2,3] [] [] t16705 = true := by
  decide +kernel
def t16704 : CertTree := (.branch false t36189 [(0,t36190),(2,t36191),(4,t36192),(6,t36193),(7,t36194)])
theorem t16704_ok : checkTreeNode 11 72 7 [0,6,0,1,0,4,0,0,2,3] [] [] t16704 = true := by
  dsimp only [t16704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36189_ok,t36190_ok,t36191_ok,t36192_ok,t36193_ok,t36194_ok]
  decide +kernel
def t16703 : CertTree := (.branch false t36183 [(1,t36184),(2,t36185),(4,t36186),(6,t36187),(7,t36188)])
theorem t16703_ok : checkTreeNode 11 72 7 [6,0,0,1,0,4,0,0,2,3] [] [] t16703 = true := by
  dsimp only [t16703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36183_ok,t36184_ok,t36185_ok,t36186_ok,t36187_ok,t36188_ok]
  decide +kernel
def t16702 : CertTree := (.dual 30 [(1,p 0x1554a39888e520d2cb),(2,p 0x1554839878c520b249),(2,p 0x153c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t16702_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,0,0,2,3] [6] [] t16702 = true := by
  decide +kernel
def t5914 : CertTree := (.branch false t16735 [(1,t16736),(4,t16737),(5,t16738),(6,t16739),(7,t16740),(8,t16741)])
theorem t5914_ok : checkTreeNode 11 72 6 [3,0,4,1,0,0,0,0,0,2] [] [] t5914 = true := by
  dsimp only [t5914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16735_ok,t16736_ok,t16737_ok,t16738_ok,t16739_ok,t16740_ok,t16741_ok]
  decide +kernel
def t5906 : CertTree := (.branch false t16709 [(0,t16710),(1,t16711),(2,t16712),(4,t16713),(5,t16714),(7,t16715)])
theorem t5906_ok : checkTreeNode 11 72 6 [0,0,0,1,0,0,4,0,2,3] [] [] t5906 = true := by
  dsimp only [t5906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16709_ok,t16710_ok,t16711_ok,t16712_ok,t16713_ok,t16714_ok,t16715_ok]
  decide +kernel
def t5905 : CertTree := (.branch false t16702 [(0,t16703),(1,t16704),(2,t16705),(4,t16706),(6,t16707),(7,t16708)])
theorem t5905_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,0,0,2,3] [] [] t5905 = true := by
  dsimp only [t5905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16702_ok,t16703_ok,t16704_ok,t16705_ok,t16706_ok,t16707_ok,t16708_ok]
  decide +kernel
def t1636 : CertTree := (.advance 2 4 t5914)
theorem t1636_ok : checkTreeNode 11 72 5 [3,0,4,1,0,0,0,0,0,2] [] [] t1636 = true := by
  dsimp only [t1636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5914_ok]
  decide +kernel
def t1634 : CertTree := (.dual 30 [(1,p 0x5555554472906962882),(2,p 0x5555513c62905922082),(2,p 0x5553cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t1634_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,0,0,2] [4] [] t1634 = true := by
  decide +kernel
def t1633 : CertTree := (.dual 9 [(1,p 0xaa668c520b245),(2,p 0x79a58a5209145),(1,p 0x318c143)] [])
theorem t1633_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,4,2,3] [] [] t1633 = true := by
  decide +kernel
def t1632 : CertTree := (.advance 8 10 t5906)
theorem t1632_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,4,0,2,3] [] [] t1632 = true := by
  dsimp only [t1632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5906_ok]
  decide +kernel
def t1631 : CertTree := (.advance 8 10 t5905)
theorem t1631_ok : checkTreeNode 11 72 5 [0,0,0,1,0,4,0,0,2,3] [] [] t1631 = true := by
  dsimp only [t1631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5905_ok]
  decide +kernel
end Pure11L72
