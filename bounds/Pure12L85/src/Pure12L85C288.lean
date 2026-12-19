import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t137959 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t137959_ok : checkTreeNode 12 85 12 [1,0,5,3,0,10,7,11,9,4,2] [] [] t137959 = true := by
  decide +kernel
def t137958 : CertTree := (.dual 16 [(2,p 0x2e4a0e2106122082),(1,p 0x1121070e1882)] [])
theorem t137958_ok : checkTreeNode 12 85 12 [1,0,5,3,11,10,7,0,9,4,2] [] [] t137958 = true := by
  decide +kernel
def t137957 : CertTree := (.conflictDup 0 3 5 7)
theorem t137957_ok : checkTreeNode 12 85 12 [1,11,5,3,0,10,7,0,9,4,2] [] [] t137957 = true := by
  decide +kernel
def t137956 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137956_ok : checkTreeNode 12 85 12 [1,0,5,3,0,10,7,0,9,4,2] [11] [] t137956 = true := by
  decide +kernel
def t137955 : CertTree := (.conflictDup 5 7 8 11)
theorem t137955_ok : checkTreeNode 12 85 12 [1,0,5,3,0,10,7,9,11,4,2] [] [] t137955 = true := by
  decide +kernel
def t137954 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t137954_ok : checkTreeNode 12 85 12 [1,0,5,3,11,10,7,9,0,4,2] [] [] t137954 = true := by
  decide +kernel
def t137953 : CertTree := (.conflictDup 1 3 6 8)
theorem t137953_ok : checkTreeNode 12 85 12 [1,11,5,3,0,10,7,9,0,4,2] [] [] t137953 = true := by
  decide +kernel
def t137952 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137952_ok : checkTreeNode 12 85 12 [1,0,5,3,0,10,7,9,0,4,2] [11] [] t137952 = true := by
  decide +kernel
def t137951 : CertTree := (.conflictDup 6 8 8 11)
theorem t137951_ok : checkTreeNode 12 85 12 [1,0,5,3,0,9,7,10,11,4,2] [] [] t137951 = true := by
  decide +kernel
def t137950 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t137950_ok : checkTreeNode 12 85 12 [1,0,5,3,11,9,7,10,0,4,2] [] [] t137950 = true := by
  decide +kernel
def t137949 : CertTree := (.conflictDup 0 3 6 8)
theorem t137949_ok : checkTreeNode 12 85 12 [1,11,5,3,0,9,7,10,0,4,2] [] [] t137949 = true := by
  decide +kernel
def t137948 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137948_ok : checkTreeNode 12 85 12 [1,0,5,3,0,9,7,10,0,4,2] [11] [] t137948 = true := by
  decide +kernel
def t137947 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t137947_ok : checkTreeNode 12 85 12 [1,0,5,3,0,7,9,10,11,4,2] [] [] t137947 = true := by
  decide +kernel
def t137946 : CertTree := (.conflictDup 2 5 6 8)
theorem t137946_ok : checkTreeNode 12 85 12 [1,0,5,3,11,7,9,10,0,4,2] [] [] t137946 = true := by
  decide +kernel
def t137945 : CertTree := (.conflictDup 1 4 6 8)
theorem t137945_ok : checkTreeNode 12 85 12 [1,11,5,3,0,7,9,10,0,4,2] [] [] t137945 = true := by
  decide +kernel
def t137944 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137944_ok : checkTreeNode 12 85 12 [1,0,5,3,0,7,9,10,0,4,2] [11] [] t137944 = true := by
  decide +kernel
def t99427 : CertTree := (.dual 10001 [(60,p 0x89e39481ca3162882),(181,p 0x89e39481ca3122082),(1205,p 0x89e314814a3122082),(120,p 0x3cd14a4122082),(121,p 0xf14a50e1882)] [])
theorem t99427_ok : checkTreeNode 12 85 11 [1,0,5,3,0,0,7,10,9,4,2] [] [] t99427 = true := by
  decide +kernel
def t99426 : CertTree := (.branch false t137956 [(1,t137957),(4,t137958),(7,t137959)])
theorem t99426_ok : checkTreeNode 12 85 11 [1,0,5,3,0,10,7,0,9,4,2] [] [] t99426 = true := by
  dsimp only [t99426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137956_ok,t137957_ok,t137958_ok,t137959_ok]
  decide +kernel
def t99425 : CertTree := (.conflictDup 3 5 8 10)
theorem t99425_ok : checkTreeNode 12 85 11 [1,0,5,3,10,0,7,0,9,4,2] [] [] t99425 = true := by
  decide +kernel
def t99424 : CertTree := (.conflictDup 1 3 8 11)
theorem t99424_ok : checkTreeNode 12 85 11 [1,10,5,3,0,0,7,0,9,4,2] [] [] t99424 = true := by
  decide +kernel
def t99423 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t99423_ok : checkTreeNode 12 85 11 [1,0,5,3,0,0,7,0,9,4,2] [10] [] t99423 = true := by
  decide +kernel
def t99422 : CertTree := (.conflictDup 6 8 8 11)
theorem t99422_ok : checkTreeNode 12 85 11 [1,0,5,3,0,0,7,9,10,4,2] [] [] t99422 = true := by
  decide +kernel
def t99421 : CertTree := (.branch false t137952 [(1,t137953),(4,t137954),(8,t137955)])
theorem t99421_ok : checkTreeNode 12 85 11 [1,0,5,3,0,10,7,9,0,4,2] [] [] t99421 = true := by
  dsimp only [t99421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137952_ok,t137953_ok,t137954_ok,t137955_ok]
  decide +kernel
def t99420 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t99420_ok : checkTreeNode 12 85 11 [1,0,5,3,10,0,7,9,0,4,2] [] [] t99420 = true := by
  decide +kernel
def t99419 : CertTree := (.conflictDup 0 3 6 8)
theorem t99419_ok : checkTreeNode 12 85 11 [1,10,5,3,0,0,7,9,0,4,2] [] [] t99419 = true := by
  decide +kernel
def t99418 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t99418_ok : checkTreeNode 12 85 11 [1,0,5,3,0,0,7,9,0,4,2] [10] [] t99418 = true := by
  decide +kernel
def t99417 : CertTree := (.conflictDup 5 7 8 11)
theorem t99417_ok : checkTreeNode 12 85 11 [1,0,5,3,0,9,7,0,10,4,2] [] [] t99417 = true := by
  decide +kernel
def t99416 : CertTree := (.branch false t137948 [(1,t137949),(4,t137950),(8,t137951)])
theorem t99416_ok : checkTreeNode 12 85 11 [1,0,5,3,0,9,7,10,0,4,2] [] [] t99416 = true := by
  dsimp only [t99416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137948_ok,t137949_ok,t137950_ok,t137951_ok]
  decide +kernel
def t99415 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t99415_ok : checkTreeNode 12 85 11 [1,0,5,3,10,9,7,0,0,4,2] [] [] t99415 = true := by
  decide +kernel
def t99414 : CertTree := (.conflictDup 0 3 5 7)
theorem t99414_ok : checkTreeNode 12 85 11 [1,10,5,3,0,9,7,0,0,4,2] [] [] t99414 = true := by
  decide +kernel
def t99413 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t99413_ok : checkTreeNode 12 85 11 [1,0,5,3,0,9,7,0,0,4,2] [10] [] t99413 = true := by
  decide +kernel
def t99412 : CertTree := (.conflictDup 5 7 8 11)
theorem t99412_ok : checkTreeNode 12 85 11 [1,0,5,3,0,7,9,0,10,4,2] [] [] t99412 = true := by
  decide +kernel
def t99411 : CertTree := (.branch false t137944 [(1,t137945),(4,t137946),(8,t137947)])
theorem t99411_ok : checkTreeNode 12 85 11 [1,0,5,3,0,7,9,10,0,4,2] [] [] t99411 = true := by
  dsimp only [t99411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137944_ok,t137945_ok,t137946_ok,t137947_ok]
  decide +kernel
def t99410 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t99410_ok : checkTreeNode 12 85 11 [1,0,5,3,10,7,9,0,0,4,2] [] [] t99410 = true := by
  decide +kernel
def t99409 : CertTree := (.conflictDup 0 3 5 7)
theorem t99409_ok : checkTreeNode 12 85 11 [1,10,5,3,0,7,9,0,0,4,2] [] [] t99409 = true := by
  decide +kernel
def t99408 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t99408_ok : checkTreeNode 12 85 11 [1,0,5,3,0,7,9,0,0,4,2] [10] [] t99408 = true := by
  decide +kernel
def t99407 : CertTree := (.conflictDup 5 7 7 9)
theorem t99407_ok : checkTreeNode 12 85 11 [1,0,0,3,0,6,8,10,4,5,2] [] [] t99407 = true := by
  decide +kernel
def t99406 : CertTree := (.dual 2 [(1,p 0x44841c48a1082)] [])
theorem t99406_ok : checkTreeNode 12 85 11 [1,0,0,3,10,6,8,0,4,5,2] [] [] t99406 = true := by
  decide +kernel
def t99405 : CertTree := (.dual 9998 [(714,p 0x2e5a0e25061e394818a3122082),(1429,p 0x10840b14a40a1082),(1428,p 0x421014a50a1082)] [])
theorem t99405_ok : checkTreeNode 12 85 11 [1,0,10,3,0,6,8,0,4,5,2] [] [] t99405 = true := by
  decide +kernel
def t99404 : CertTree := (.conflictDup 0 2 8 11)
theorem t99404_ok : checkTreeNode 12 85 11 [1,10,0,3,0,6,8,0,4,5,2] [] [] t99404 = true := by
  decide +kernel
def t99403 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t99403_ok : checkTreeNode 12 85 11 [1,0,0,3,0,6,8,0,4,5,2] [10] [] t99403 = true := by
  decide +kernel
def t99402 : CertTree := (.dual 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] [])
theorem t99402_ok : checkTreeNode 12 85 11 [1,6,0,3,8,0,0,5,4,10,2] [] [] t99402 = true := by
  decide +kernel
def t99401 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t99401_ok : checkTreeNode 12 85 11 [1,6,0,3,8,0,10,5,4,0,2] [] [] t99401 = true := by
  decide +kernel
def t99400 : CertTree := (.dual 10004 [(488,p 0xb96a48b520b92730939441c834518828c2),(732,p 0x2e5a922d482641cc2c418820c2),(1707,p 0x5294)] [])
theorem t99400_ok : checkTreeNode 12 85 11 [1,6,0,3,8,10,0,5,4,0,2] [] [] t99400 = true := by
  decide +kernel
def t99399 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t99399_ok : checkTreeNode 12 85 11 [1,6,10,3,8,0,0,5,4,0,2] [] [] t99399 = true := by
  decide +kernel
def t99398 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t99398_ok : checkTreeNode 12 85 11 [1,6,0,3,8,0,0,5,4,0,2] [10] [] t99398 = true := by
  decide +kernel
def t61518 : CertTree := (.branch false t99423 [(1,t99424),(4,t99425),(5,t99426),(7,t99427)])
theorem t61518_ok : checkTreeNode 12 85 10 [1,0,5,3,0,0,7,0,9,4,2] [] [] t61518 = true := by
  dsimp only [t61518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99423_ok,t99424_ok,t99425_ok,t99426_ok,t99427_ok]
  decide +kernel
def t61517 : CertTree := (.branch false t99418 [(1,t99419),(4,t99420),(5,t99421),(8,t99422)])
theorem t61517_ok : checkTreeNode 12 85 10 [1,0,5,3,0,0,7,9,0,4,2] [] [] t61517 = true := by
  dsimp only [t61517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99418_ok,t99419_ok,t99420_ok,t99421_ok,t99422_ok]
  decide +kernel
def t61516 : CertTree := (.branch false t99413 [(1,t99414),(4,t99415),(7,t99416),(8,t99417)])
theorem t61516_ok : checkTreeNode 12 85 10 [1,0,5,3,0,9,7,0,0,4,2] [] [] t61516 = true := by
  dsimp only [t61516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99413_ok,t99414_ok,t99415_ok,t99416_ok,t99417_ok]
  decide +kernel
def t61515 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t61515_ok : checkTreeNode 12 85 10 [1,0,5,3,9,0,7,0,0,4,2] [] [] t61515 = true := by
  decide +kernel
def t61514 : CertTree := (.dual 10000 [(3333,p 0x1744841c7962948),(3334,p 0x21081a294a)] [])
theorem t61514_ok : checkTreeNode 12 85 10 [1,9,5,3,0,0,7,0,0,4,2] [] [] t61514 = true := by
  decide +kernel
def t61513 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t61513_ok : checkTreeNode 12 85 10 [1,0,5,3,0,0,7,0,0,4,2] [9] [] t61513 = true := by
  decide +kernel
def t61512 : CertTree := (.dual 10002 [(556,p 0x5d320e61e314818a3122082),(277,p 0x5d320e61e314814a3122082),(556,p 0x5d120e61e314814a3122082),(278,p 0x4d11ce61a294814a3122082)] [])
theorem t61512_ok : checkTreeNode 12 85 10 [1,0,5,3,0,7,0,0,9,4,2] [] [] t61512 = true := by
  decide +kernel
def t61511 : CertTree := (.dual 10002 [(833,p 0xb96941120e61e314818a3122082),(834,p 0xb96941120e61a314814a3122082)] [])
theorem t61511_ok : checkTreeNode 12 85 10 [1,0,5,3,0,7,0,9,0,4,2] [] [] t61511 = true := by
  decide +kernel
def t61510 : CertTree := (.branch false t99408 [(1,t99409),(4,t99410),(7,t99411),(8,t99412)])
theorem t61510_ok : checkTreeNode 12 85 10 [1,0,5,3,0,7,9,0,0,4,2] [] [] t61510 = true := by
  dsimp only [t61510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99408_ok,t99409_ok,t99410_ok,t99411_ok,t99412_ok]
  decide +kernel
def t61509 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t61509_ok : checkTreeNode 12 85 10 [1,0,5,3,9,7,0,0,0,4,2] [] [] t61509 = true := by
  decide +kernel
def t61508 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t61508_ok : checkTreeNode 12 85 10 [1,9,5,3,0,7,0,0,0,4,2] [] [] t61508 = true := by
  decide +kernel
def t61507 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t61507_ok : checkTreeNode 12 85 10 [1,0,5,3,0,7,0,0,0,4,2] [9] [] t61507 = true := by
  decide +kernel
def t61506 : CertTree := (.branch false t99403 [(1,t99404),(2,t99405),(4,t99406),(7,t99407)])
theorem t61506_ok : checkTreeNode 12 85 10 [1,0,0,3,0,6,8,0,4,5,2] [] [] t61506 = true := by
  dsimp only [t61506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99403_ok,t99404_ok,t99405_ok,t99406_ok,t99407_ok]
  decide +kernel
def t61505 : CertTree := (.branch false t99398 [(2,t99399),(5,t99400),(6,t99401),(9,t99402)])
theorem t61505_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,0,5,4,0,2] [] [] t61505 = true := by
  dsimp only [t61505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99398_ok,t99399_ok,t99400_ok,t99401_ok,t99402_ok]
  decide +kernel
def t32674 : CertTree := (.branch false t61513 [(1,t61514),(4,t61515),(5,t61516),(7,t61517),(8,t61518)])
theorem t32674_ok : checkTreeNode 12 85 9 [1,0,5,3,0,0,7,0,0,4,2] [] [] t32674 = true := by
  dsimp only [t32674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61513_ok,t61514_ok,t61515_ok,t61516_ok,t61517_ok,t61518_ok]
  decide +kernel
def t32673 : CertTree := (.branch false t61507 [(1,t61508),(4,t61509),(6,t61510),(7,t61511),(8,t61512)])
theorem t32673_ok : checkTreeNode 12 85 9 [1,0,5,3,0,7,0,0,0,4,2] [] [] t32673 = true := by
  dsimp only [t32673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61507_ok,t61508_ok,t61509_ok,t61510_ok,t61511_ok,t61512_ok]
  decide +kernel
def t32672 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32672_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,6,8,4,5,2] [] [] t32672 = true := by
  decide +kernel
def t32671 : CertTree := (.dual 10000 [(769,p 0x5cb41c4a0c3c72905922082),(2308,p 0x42102c529048a1082),(385,p 0xa1082)] [])
theorem t32671_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,6,0,4,5,2] [] [] t32671 = true := by
  decide +kernel
def t32670 : CertTree := (.conflictDup 3 5 8 11)
theorem t32670_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,6,0,4,5,2] [] [] t32670 = true := by
  decide +kernel
def t32669 : CertTree := (.conflictDup 2 4 8 11)
theorem t32669_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,6,0,4,5,2] [] [] t32669 = true := by
  decide +kernel
def t32668 : CertTree := (.conflictDup 0 2 8 10)
theorem t32668_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,6,0,4,5,2] [] [] t32668 = true := by
  decide +kernel
def t32667 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32667_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,6,0,4,5,2] [8] [] t32667 = true := by
  decide +kernel
def t32666 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32666_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,0,8,4,5,2] [] [] t32666 = true := by
  decide +kernel
def t32665 : CertTree := (.advance 8 10 t61506)
theorem t32665_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,8,0,4,5,2] [] [] t32665 = true := by
  dsimp only [t32665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61506_ok]
  decide +kernel
def t32664 : CertTree := (.conflictDup 3 5 8 11)
theorem t32664_ok : checkTreeNode 12 85 9 [1,0,0,3,8,6,0,0,4,5,2] [] [] t32664 = true := by
  decide +kernel
def t32663 : CertTree := (.conflictDup 2 4 8 11)
theorem t32663_ok : checkTreeNode 12 85 9 [1,0,8,3,0,6,0,0,4,5,2] [] [] t32663 = true := by
  decide +kernel
def t32662 : CertTree := (.conflictDup 0 2 8 10)
theorem t32662_ok : checkTreeNode 12 85 9 [1,8,0,3,0,6,0,0,4,5,2] [] [] t32662 = true := by
  decide +kernel
def t32661 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32661_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,0,0,4,5,2] [8] [] t32661 = true := by
  decide +kernel
def t32660 : CertTree := (.dual 10002 [(833,p 0x2679a314824418820c2),(834,p 0x2279a294824418820c2),(4166,p 0x79a294a)] [])
theorem t32660_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,0,5,4,8,2] [] [] t32660 = true := by
  decide +kernel
def t32659 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32659_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,8,5,4,0,2] [] [] t32659 = true := by
  decide +kernel
def t32658 : CertTree := (.dual 10000 [(217,p 0x172d4916a4172ce626494834518828c2),(1305,p 0x172d4916a41320e61a314824418820c2),(1739,p 0x294a)] [])
theorem t32658_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,0,5,4,0,2] [] [] t32658 = true := by
  decide +kernel
def t32657 : CertTree := (.advance 7 9 t61505)
theorem t32657_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,0,5,4,0,2] [] [] t32657 = true := by
  dsimp only [t32657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61505_ok]
  decide +kernel
def t32656 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t32656_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,0,5,4,0,2] [] [] t32656 = true := by
  decide +kernel
def t32655 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t32655_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,0,5,4,0,2] [8] [] t32655 = true := by
  decide +kernel
def t16402 : CertTree := (.dual 200 [(4,p 0xbae89e39481ca3162882),(2,p 0xba689e314818a3122082),(17,p 0xba689e314814a3122082),(2,p 0xba279e314814a3122082),(7,p 0x9a279a294814a3122082),(17,p 0x1e318c)] [])
theorem t16402_ok : checkTreeNode 12 85 8 [1,0,5,3,0,0,0,0,7,4,2] [] [] t16402 = true := by
  decide +kernel
def t16401 : CertTree := (.dual 10004 [(313,p 0x172d282689e394818a3162882),(312,p 0x172d282689e314818a3122082),(938,p 0x172d282289a314814a3122082),(624,p 0x1e318c),(1563,p 0x39ce)] [])
theorem t16401_ok : checkTreeNode 12 85 8 [1,0,5,3,0,0,0,7,0,4,2] [] [] t16401 = true := by
  decide +kernel
def t16400 : CertTree := (.advance 2 4 t32674)
theorem t16400_ok : checkTreeNode 12 85 8 [1,0,5,3,0,0,7,0,0,4,2] [] [] t16400 = true := by
  dsimp only [t16400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32674_ok]
  decide +kernel
def t16399 : CertTree := (.advance 2 4 t32673)
theorem t16399_ok : checkTreeNode 12 85 8 [1,0,5,3,0,7,0,0,0,4,2] [] [] t16399 = true := by
  dsimp only [t16399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32673_ok]
  decide +kernel
def t16398 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t16398_ok : checkTreeNode 12 85 8 [1,0,5,3,7,0,0,0,0,4,2] [] [] t16398 = true := by
  decide +kernel
def t16397 : CertTree := (.conflictDup 0 2 2 4)
theorem t16397_ok : checkTreeNode 12 85 8 [1,7,5,3,0,0,0,0,0,4,2] [] [] t16397 = true := by
  decide +kernel
def t16396 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a3162882),(1,p 0x2eba689e314814a3122082),(2,p 0x175d144f18a4122082),(3,p 0x174513cd14a40e1882),(1,p 0x113cd14a50a1082)] [])
theorem t16396_ok : checkTreeNode 12 85 8 [1,0,5,3,0,0,0,0,0,4,2] [7] [] t16396 = true := by
  decide +kernel
def t16395 : CertTree := (.branch false t32667 [(1,t32668),(2,t32669),(4,t32670),(5,t32671),(7,t32672)])
theorem t16395_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,6,0,4,5,2] [] [] t16395 = true := by
  dsimp only [t16395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32667_ok,t32668_ok,t32669_ok,t32670_ok,t32671_ok,t32672_ok]
  decide +kernel
def t16394 : CertTree := (.branch false t32661 [(1,t32662),(2,t32663),(4,t32664),(6,t32665),(7,t32666)])
theorem t16394_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,0,0,4,5,2] [] [] t16394 = true := by
  dsimp only [t16394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32661_ok,t32662_ok,t32663_ok,t32664_ok,t32665_ok,t32666_ok]
  decide +kernel
def t16393 : CertTree := (.branch false t32655 [(2,t32656),(4,t32657),(5,t32658),(6,t32659),(9,t32660)])
theorem t16393_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,0,5,4,0,2] [] [] t16393 = true := by
  dsimp only [t16393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32655_ok,t32656_ok,t32657_ok,t32658_ok,t32659_ok,t32660_ok]
  decide +kernel
def t7612 : CertTree := (.branch false t16396 [(1,t16397),(4,t16398),(5,t16399),(6,t16400),(7,t16401),(8,t16402)])
theorem t7612_ok : checkTreeNode 12 85 7 [1,0,5,3,0,0,0,0,0,4,2] [] [] t7612 = true := by
  dsimp only [t7612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16396_ok,t16397_ok,t16398_ok,t16399_ok,t16400_ok,t16401_ok,t16402_ok]
  decide +kernel
def t7611 : CertTree := (.dual 10004 [(152,p 0x5d34472906922082),(1212,p 0x4d13c62905922082),(151,p 0x44d34629048a1082),(758,p 0x3cd14a50a1082)] [])
theorem t7611_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,6,4,5,2] [] [] t7611 = true := by
  decide +kernel
def t7610 : CertTree := (.advance 9 11 t16395)
theorem t7610_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,6,0,4,5,2] [] [] t7610 = true := by
  dsimp only [t7610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16395_ok]
  decide +kernel
def t7609 : CertTree := (.advance 9 11 t16394)
theorem t7609_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,0,0,4,5,2] [] [] t7609 = true := by
  dsimp only [t7609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16394_ok]
  decide +kernel
def t7608 : CertTree := (.conflictDup 3 5 8 10)
theorem t7608_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,0,0,4,5,2] [] [] t7608 = true := by
  decide +kernel
def t7607 : CertTree := (.conflictDup 2 4 8 10)
theorem t7607_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,0,0,4,5,2] [] [] t7607 = true := by
  decide +kernel
def t7606 : CertTree := (.conflictDup 0 2 9 11)
theorem t7606_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,0,0,4,5,2] [] [] t7606 = true := by
  decide +kernel
def t7605 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t7605_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,0,4,5,2] [6] [] t7605 = true := by
  decide +kernel
def t7604 : CertTree := (.dual 10004 [(152,p 0x5d34472906922082),(1212,p 0x4d13c62905922082),(151,p 0x44d34629048a1082),(758,p 0x3cd14a50a1082)] [])
theorem t7604_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,5,4,6,2] [] [] t7604 = true := by
  decide +kernel
def t7603 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t7603_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,6,5,4,0,2] [] [] t7603 = true := by
  decide +kernel
def t7602 : CertTree := (.dual 10003 [(1429,p 0x2e5a922d482649cc3c62905922082),(714,p 0x16a50b14a40a1082)] [])
theorem t7602_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,0,5,4,0,2] [] [] t7602 = true := by
  decide +kernel
def t7601 : CertTree := (.conflictDup 3 5 7 9)
theorem t7601_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,0,5,4,0,2] [] [] t7601 = true := by
  decide +kernel
def t7600 : CertTree := (.conflictDup 2 4 7 9)
theorem t7600_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,0,5,4,0,2] [] [] t7600 = true := by
  decide +kernel
def t7599 : CertTree := (.advance 0 2 t16393)
theorem t7599_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,0,5,4,0,2] [] [] t7599 = true := by
  dsimp only [t7599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16393_ok]
  decide +kernel
def t7598 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d34472906962882),(1,p 0x5cb5245a904d13c62905922082),(2,p 0x5cb5245a904513c62904922082),(3,p 0x2e5a9244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t7598_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,5,4,0,2] [6] [] t7598 = true := by
  decide +kernel
def t2947 : CertTree := (.advance 9 11 t7612)
theorem t2947_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,0,0,4,2] [] [] t2947 = true := by
  dsimp only [t2947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7612_ok]
  decide +kernel
def t2946 : CertTree := (.conflictDup 0 2 9 11)
theorem t2946_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,0,0,4,2] [] [] t2946 = true := by
  decide +kernel
def t2945 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t2945_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,0,4,2] [5] [] t2945 = true := by
  decide +kernel
def t2944 : CertTree := (.branch false t7605 [(1,t7606),(2,t7607),(4,t7608),(5,t7609),(6,t7610),(7,t7611)])
theorem t2944_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,4,5,2] [] [] t2944 = true := by
  dsimp only [t2944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7605_ok,t7606_ok,t7607_ok,t7608_ok,t7609_ok,t7610_ok,t7611_ok]
  decide +kernel
def t2943 : CertTree := (.branch false t7598 [(1,t7599),(2,t7600),(4,t7601),(5,t7602),(6,t7603),(9,t7604)])
theorem t2943_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,5,4,0,2] [] [] t2943 = true := by
  dsimp only [t2943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7598_ok,t7599_ok,t7600_ok,t7601_ok,t7602_ok,t7603_ok,t7604_ok]
  decide +kernel
end Pure12L85
