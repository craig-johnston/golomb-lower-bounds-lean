import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230067 : CertTree := (.conflictDup 0 4 5 8)
theorem t230067_ok : checkTreeNode 11 72 18 [1,7,17,3,9,13,5,10,4,2] [11] [] t230067 = true := by
  decide +kernel
def t230066 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230066_ok : checkTreeNode 11 72 18 [1,7,0,3,9,13,5,10,4,2] [17,11] [] t230066 = true := by
  decide +kernel
def t229163 : CertTree := (.conflictDup 3 6 7 10)
theorem t229163_ok : checkTreeNode 11 72 17 [1,5,4,16,3,8,7,13,12,2] [] [] t229163 = true := by
  decide +kernel
def t229162 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229162_ok : checkTreeNode 11 72 17 [1,5,4,0,3,8,7,13,12,2] [16] [] t229162 = true := by
  decide +kernel
def t229148 : CertTree := (.conflictDup 1 3 5 9)
theorem t229148_ok : checkTreeNode 11 72 17 [1,13,16,3,7,8,12,5,4,2] [] [] t229148 = true := by
  decide +kernel
def t229147 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229147_ok : checkTreeNode 11 72 17 [1,13,0,3,7,8,12,5,4,2] [16] [] t229147 = true := by
  decide +kernel
def t229146 : CertTree := (.branch false t230066 [(2,t230067)])
theorem t229146_ok : checkTreeNode 11 72 17 [1,7,0,3,9,13,5,10,4,2] [11] [] t229146 = true := by
  dsimp only [t229146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230066_ok,t230067_ok]
  decide +kernel
def t227041 : CertTree := (.conflictDup 0 6 6 9)
theorem t227041_ok : checkTreeNode 11 72 16 [1,5,4,13,3,8,15,7,12,2] [] [] t227041 = true := by
  decide +kernel
def t227040 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t227040_ok : checkTreeNode 11 72 16 [1,5,4,13,3,8,0,7,12,2] [15] [] t227040 = true := by
  decide +kernel
def t227039 : CertTree := (.branch false t229162 [(3,t229163)])
theorem t227039_ok : checkTreeNode 11 72 16 [1,5,4,0,3,8,7,13,12,2] [] [] t227039 = true := by
  dsimp only [t227039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229162_ok,t229163_ok]
  decide +kernel
def t227014 : CertTree := (.branch false t229147 [(2,t229148)])
theorem t227014_ok : checkTreeNode 11 72 16 [1,13,0,3,7,8,12,5,4,2] [] [] t227014 = true := by
  dsimp only [t227014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229147_ok,t229148_ok]
  decide +kernel
def t227013 : CertTree := (.advance 7 10 t229146)
theorem t227013_ok : checkTreeNode 11 72 16 [1,7,0,3,9,13,5,10,4,2] [11] [] t227013 = true := by
  dsimp only [t227013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229146_ok]
  decide +kernel
def t223005 : CertTree := (.branch false t227040 [(6,t227041)])
theorem t223005_ok : checkTreeNode 11 72 15 [1,5,4,13,3,8,0,7,12,2] [] [] t223005 = true := by
  dsimp only [t223005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227040_ok,t227041_ok]
  decide +kernel
def t223004 : CertTree := (.advance 5 7 t227039)
theorem t223004_ok : checkTreeNode 11 72 15 [1,5,4,0,3,8,7,13,12,2] [] [] t223004 = true := by
  dsimp only [t223004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227039_ok]
  decide +kernel
def t222935 : CertTree := (.advance 4 6 t227014)
theorem t222935_ok : checkTreeNode 11 72 15 [1,13,0,3,7,8,12,5,4,2] [] [] t222935 = true := by
  dsimp only [t222935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227014_ok]
  decide +kernel
def t222934 : CertTree := (.conflictDup 0 4 6 9)
theorem t222934_ok : checkTreeNode 11 72 15 [1,12,7,3,0,8,14,5,4,2] [] [] t222934 = true := by
  decide +kernel
def t222933 : CertTree := (.conflictDup 1 4 4 6)
theorem t222933_ok : checkTreeNode 11 72 15 [1,12,7,3,14,8,0,5,4,2] [] [] t222933 = true := by
  decide +kernel
def t222932 : CertTree := (.dual 1 [] [])
theorem t222932_ok : checkTreeNode 11 72 15 [1,12,7,3,0,8,0,5,4,2] [14] [] t222932 = true := by
  decide +kernel
def t222931 : CertTree := (.conflictDup 1 3 6 10)
theorem t222931_ok : checkTreeNode 11 72 15 [1,7,14,3,13,12,10,5,4,2] [] [] t222931 = true := by
  decide +kernel
def t222930 : CertTree := (.dual 1 [] [])
theorem t222930_ok : checkTreeNode 11 72 15 [1,7,0,3,13,12,10,5,4,2] [14] [] t222930 = true := by
  decide +kernel
def t222929 : CertTree := (.conflictDup 3 6 6 10)
theorem t222929_ok : checkTreeNode 11 72 15 [1,7,13,3,12,10,14,5,4,2] [] [] t222929 = true := by
  decide +kernel
def t222928 : CertTree := (.dual 1 [] [])
theorem t222928_ok : checkTreeNode 11 72 15 [1,7,13,3,12,10,0,5,4,2] [14] [] t222928 = true := by
  decide +kernel
def t222927 : CertTree := (.conflictDup 4 7 7 10)
theorem t222927_ok : checkTreeNode 11 72 15 [1,9,0,3,8,7,5,14,4,2] [13] [] t222927 = true := by
  decide +kernel
def t222926 : CertTree := (.conflictDup 1 3 3 7)
theorem t222926_ok : checkTreeNode 11 72 15 [1,9,14,3,8,7,5,0,4,2] [13] [] t222926 = true := by
  decide +kernel
def t222925 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222925_ok : checkTreeNode 11 72 15 [1,9,0,3,8,7,5,0,4,2] [14,13] [] t222925 = true := by
  decide +kernel
def t222924 : CertTree := (.conflictDup 1 4 7 10)
theorem t222924_ok : checkTreeNode 11 72 15 [1,9,8,3,0,7,5,14,4,2] [13] [] t222924 = true := by
  decide +kernel
def t222923 : CertTree := (.conflictDup 0 4 4 6)
theorem t222923_ok : checkTreeNode 11 72 15 [1,9,8,3,14,7,5,0,4,2] [13] [] t222923 = true := by
  decide +kernel
def t222922 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t222922_ok : checkTreeNode 11 72 15 [1,9,8,3,0,7,5,0,4,2] [14,13] [] t222922 = true := by
  decide +kernel
def t222921 : CertTree := (.advance 6 8 t227013)
theorem t222921_ok : checkTreeNode 11 72 15 [1,7,0,3,9,13,5,10,4,2] [11] [] t222921 = true := by
  dsimp only [t222921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227013_ok]
  decide +kernel
def t213570 : CertTree := (.conflictDup 5 7 7 10)
theorem t213570_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,13,7,12,2] [] [] t213570 = true := by
  decide +kernel
def t213569 : CertTree := (.advance 8 10 t223005)
theorem t213569_ok : checkTreeNode 11 72 14 [1,5,4,13,3,8,0,7,12,2] [] [] t213569 = true := by
  dsimp only [t213569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223005_ok]
  decide +kernel
def t213568 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t213568_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,0,7,12,2] [13] [] t213568 = true := by
  decide +kernel
def t213567 : CertTree := (.conflictDup 5 7 7 9)
theorem t213567_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,12,7,13,2] [] [] t213567 = true := by
  decide +kernel
def t213566 : CertTree := (.conflictDup 2 5 5 7)
theorem t213566_ok : checkTreeNode 11 72 14 [1,5,4,13,3,8,12,7,0,2] [] [] t213566 = true := by
  decide +kernel
def t213565 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t213565_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,12,7,0,2] [13] [] t213565 = true := by
  decide +kernel
def t213564 : CertTree := (.advance 8 10 t223004)
theorem t213564_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,7,13,12,2] [] [] t213564 = true := by
  dsimp only [t213564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223004_ok]
  decide +kernel
def t213563 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t213563_ok : checkTreeNode 11 72 14 [1,5,4,13,3,8,7,0,12,2] [] [] t213563 = true := by
  decide +kernel
def t213562 : CertTree := (.dual 4 [(1,p 0x2508162906),(2,p 0x4210)] [])
theorem t213562_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,7,0,12,2] [13] [] t213562 = true := by
  decide +kernel
def t213561 : CertTree := (.conflictDup 5 7 8 10)
theorem t213561_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,7,12,13,2] [] [] t213561 = true := by
  decide +kernel
def t213560 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t213560_ok : checkTreeNode 11 72 14 [1,5,4,13,3,8,7,12,0,2] [] [] t213560 = true := by
  decide +kernel
def t213559 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t213559_ok : checkTreeNode 11 72 14 [1,5,4,0,3,8,7,12,0,2] [13] [] t213559 = true := by
  decide +kernel
def t213415 : CertTree := (.conflictDup 2 5 6 10)
theorem t213415_ok : checkTreeNode 11 72 14 [1,0,13,3,7,8,12,5,4,2] [] [] t213415 = true := by
  decide +kernel
def t213414 : CertTree := (.advance 0 2 t222935)
theorem t213414_ok : checkTreeNode 11 72 14 [1,13,0,3,7,8,12,5,4,2] [] [] t213414 = true := by
  dsimp only [t213414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222935_ok]
  decide +kernel
def t213413 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t213413_ok : checkTreeNode 11 72 14 [1,0,0,3,7,8,12,5,4,2] [13] [] t213413 = true := by
  decide +kernel
def t213412 : CertTree := (.conflictDup 2 5 6 10)
theorem t213412_ok : checkTreeNode 11 72 14 [1,0,7,3,13,8,12,5,4,2] [] [] t213412 = true := by
  decide +kernel
def t213411 : CertTree := (.conflictDup 1 4 6 10)
theorem t213411_ok : checkTreeNode 11 72 14 [1,13,7,3,0,8,12,5,4,2] [] [] t213411 = true := by
  decide +kernel
def t213410 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t213410_ok : checkTreeNode 11 72 14 [1,0,7,3,0,8,12,5,4,2] [13] [] t213410 = true := by
  decide +kernel
def t213409 : CertTree := (.conflictDup 2 5 6 9)
theorem t213409_ok : checkTreeNode 11 72 14 [1,0,7,3,12,8,13,5,4,2] [] [] t213409 = true := by
  decide +kernel
def t213408 : CertTree := (.conflictDup 1 3 4 6)
theorem t213408_ok : checkTreeNode 11 72 14 [1,13,7,3,12,8,0,5,4,2] [] [] t213408 = true := by
  decide +kernel
def t213407 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t213407_ok : checkTreeNode 11 72 14 [1,0,7,3,12,8,0,5,4,2] [13] [] t213407 = true := by
  decide +kernel
def t213406 : CertTree := (.branch false t222932 [(4,t222933),(6,t222934)])
theorem t213406_ok : checkTreeNode 11 72 14 [1,12,7,3,0,8,0,5,4,2] [] [] t213406 = true := by
  dsimp only [t213406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222932_ok,t222933_ok,t222934_ok]
  decide +kernel
def t213405 : CertTree := (.branch false t222930 [(2,t222931)])
theorem t213405_ok : checkTreeNode 11 72 14 [1,7,0,3,13,12,10,5,4,2] [] [] t213405 = true := by
  dsimp only [t213405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222930_ok,t222931_ok]
  decide +kernel
def t213404 : CertTree := (.conflictDup 0 3 6 10)
theorem t213404_ok : checkTreeNode 11 72 14 [1,7,13,3,0,12,10,5,4,2] [] [] t213404 = true := by
  decide +kernel
def t213403 : CertTree := (.dual 2 [(2,p 0x294a)] [])
theorem t213403_ok : checkTreeNode 11 72 14 [1,7,0,3,0,12,10,5,4,2] [13] [] t213403 = true := by
  decide +kernel
def t213402 : CertTree := (.conflictDup 4 6 6 10)
theorem t213402_ok : checkTreeNode 11 72 14 [1,7,0,3,13,10,12,5,4,2] [] [] t213402 = true := by
  decide +kernel
def t213401 : CertTree := (.conflictDup 1 4 6 10)
theorem t213401_ok : checkTreeNode 11 72 14 [1,7,13,3,0,10,12,5,4,2] [] [] t213401 = true := by
  decide +kernel
def t213400 : CertTree := (.dual 2 [(2,p 0x294a)] [])
theorem t213400_ok : checkTreeNode 11 72 14 [1,7,0,3,0,10,12,5,4,2] [13] [] t213400 = true := by
  decide +kernel
def t213399 : CertTree := (.conflictDup 4 6 6 9)
theorem t213399_ok : checkTreeNode 11 72 14 [1,7,0,3,12,10,13,5,4,2] [] [] t213399 = true := by
  decide +kernel
def t213398 : CertTree := (.branch false t222928 [(6,t222929)])
theorem t213398_ok : checkTreeNode 11 72 14 [1,7,13,3,12,10,0,5,4,2] [] [] t213398 = true := by
  dsimp only [t213398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222928_ok,t222929_ok]
  decide +kernel
def t213397 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t213397_ok : checkTreeNode 11 72 14 [1,7,0,3,12,10,0,5,4,2] [13] [] t213397 = true := by
  decide +kernel
def t213396 : CertTree := (.conflictDup 1 4 6 9)
theorem t213396_ok : checkTreeNode 11 72 14 [1,7,12,3,0,10,13,5,4,2] [] [] t213396 = true := by
  decide +kernel
def t213395 : CertTree := (.conflictDup 0 4 4 6)
theorem t213395_ok : checkTreeNode 11 72 14 [1,7,12,3,13,10,0,5,4,2] [] [] t213395 = true := by
  decide +kernel
def t213394 : CertTree := (.dual 1 [] [])
theorem t213394_ok : checkTreeNode 11 72 14 [1,7,12,3,0,10,0,5,4,2] [13] [] t213394 = true := by
  decide +kernel
def t213393 : CertTree := (.conflictDup 3 6 6 8)
theorem t213393_ok : checkTreeNode 11 72 14 [1,9,0,3,8,7,5,13,4,2] [] [] t213393 = true := by
  decide +kernel
def t213392 : CertTree := (.conflictDup 0 3 3 7)
theorem t213392_ok : checkTreeNode 11 72 14 [1,9,13,3,8,7,5,0,4,2] [] [] t213392 = true := by
  decide +kernel
def t213391 : CertTree := (.branch false t222925 [(2,t222926),(7,t222927)])
theorem t213391_ok : checkTreeNode 11 72 14 [1,9,0,3,8,7,5,0,4,2] [13] [] t213391 = true := by
  dsimp only [t213391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222925_ok,t222926_ok,t222927_ok]
  decide +kernel
def t213390 : CertTree := (.conflictDup 1 3 7 9)
theorem t213390_ok : checkTreeNode 11 72 14 [1,9,8,3,0,7,5,13,4,2] [] [] t213390 = true := by
  decide +kernel
def t213389 : CertTree := (.conflictDup 1 4 4 6)
theorem t213389_ok : checkTreeNode 11 72 14 [1,9,8,3,13,7,5,0,4,2] [] [] t213389 = true := by
  decide +kernel
def t213388 : CertTree := (.branch false t222922 [(4,t222923),(7,t222924)])
theorem t213388_ok : checkTreeNode 11 72 14 [1,9,8,3,0,7,5,0,4,2] [13] [] t213388 = true := by
  dsimp only [t213388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222922_ok,t222923_ok,t222924_ok]
  decide +kernel
def t213387 : CertTree := (.conflictDup 4 6 6 9)
theorem t213387_ok : checkTreeNode 11 72 14 [1,8,0,3,7,13,5,11,4,2] [12] [] t213387 = true := by
  decide +kernel
def t213386 : CertTree := (.conflictDup 0 3 6 10)
theorem t213386_ok : checkTreeNode 11 72 14 [1,8,13,3,7,0,5,11,4,2] [12] [] t213386 = true := by
  decide +kernel
def t213385 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213385_ok : checkTreeNode 11 72 14 [1,8,0,3,7,0,5,11,4,2] [13,12] [] t213385 = true := by
  decide +kernel
def t213384 : CertTree := (.conflictDup 4 6 6 8)
theorem t213384_ok : checkTreeNode 11 72 14 [1,8,0,3,7,11,5,13,4,2] [12] [] t213384 = true := by
  decide +kernel
def t213383 : CertTree := (.conflictDup 2 4 5 7)
theorem t213383_ok : checkTreeNode 11 72 14 [1,8,13,3,7,11,5,0,4,2] [12] [] t213383 = true := by
  decide +kernel
def t213382 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213382_ok : checkTreeNode 11 72 14 [1,8,0,3,7,11,5,0,4,2] [13,12] [] t213382 = true := by
  decide +kernel
def t213381 : CertTree := (.conflictDup 0 4 7 10)
theorem t213381_ok : checkTreeNode 11 72 14 [1,8,7,3,11,12,5,13,4,2] [] [] t213381 = true := by
  decide +kernel
def t213380 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t213380_ok : checkTreeNode 11 72 14 [1,8,7,3,11,12,5,0,4,2] [13] [] t213380 = true := by
  decide +kernel
def t213379 : CertTree := (.advance 7 9 t222921)
theorem t213379_ok : checkTreeNode 11 72 14 [1,7,0,3,9,13,5,10,4,2] [11] [] t213379 = true := by
  dsimp only [t213379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222921_ok]
  decide +kernel
def t213378 : CertTree := (.conflictDup 2 4 7 10)
theorem t213378_ok : checkTreeNode 11 72 14 [1,7,13,3,9,0,5,10,4,2] [11] [] t213378 = true := by
  decide +kernel
def t213377 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213377_ok : checkTreeNode 11 72 14 [1,7,0,3,9,0,5,10,4,2] [13,11] [] t213377 = true := by
  decide +kernel
def t213376 : CertTree := (.conflictDup 4 6 7 10)
theorem t213376_ok : checkTreeNode 11 72 14 [1,7,0,3,9,10,5,13,4,2] [11] [] t213376 = true := by
  decide +kernel
def t213375 : CertTree := (.conflictDup 0 4 4 7)
theorem t213375_ok : checkTreeNode 11 72 14 [1,7,13,3,9,10,5,0,4,2] [11] [] t213375 = true := by
  decide +kernel
def t213374 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213374_ok : checkTreeNode 11 72 14 [1,7,0,3,9,10,5,0,4,2] [13,11] [] t213374 = true := by
  decide +kernel
def t213373 : CertTree := (.conflictDup 1 4 7 10)
theorem t213373_ok : checkTreeNode 11 72 14 [1,7,9,3,11,10,5,13,4,2] [] [] t213373 = true := by
  decide +kernel
def t213372 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t213372_ok : checkTreeNode 11 72 14 [1,7,9,3,11,10,5,0,4,2] [13] [] t213372 = true := by
  decide +kernel
def t194737 : CertTree := (.conflictDup 5 7 7 10)
theorem t194737_ok : checkTreeNode 11 72 13 [1,5,4,0,3,12,8,7,11,2] [] [] t194737 = true := by
  decide +kernel
def t194736 : CertTree := (.conflictDup 3 5 6 8)
theorem t194736_ok : checkTreeNode 11 72 13 [1,5,4,12,3,0,8,7,11,2] [] [] t194736 = true := by
  decide +kernel
def t194735 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t194735_ok : checkTreeNode 11 72 13 [1,5,4,0,3,0,8,7,11,2] [12] [] t194735 = true := by
  decide +kernel
def t194734 : CertTree := (.conflictDup 4 6 8 10)
theorem t194734_ok : checkTreeNode 11 72 13 [1,5,4,0,3,11,8,7,12,2] [] [] t194734 = true := by
  decide +kernel
def t194733 : CertTree := (.conflictDup 3 5 6 8)
theorem t194733_ok : checkTreeNode 11 72 13 [1,5,4,12,3,11,8,7,0,2] [] [] t194733 = true := by
  decide +kernel
def t194732 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t194732_ok : checkTreeNode 11 72 13 [1,5,4,0,3,11,8,7,0,2] [12] [] t194732 = true := by
  decide +kernel
def t194731 : CertTree := (.branch false t213568 [(3,t213569),(6,t213570)])
theorem t194731_ok : checkTreeNode 11 72 13 [1,5,4,0,3,8,0,7,12,2] [] [] t194731 = true := by
  dsimp only [t194731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213568_ok,t213569_ok,t213570_ok]
  decide +kernel
def t194730 : CertTree := (.branch false t213565 [(3,t213566),(8,t213567)])
theorem t194730_ok : checkTreeNode 11 72 13 [1,5,4,0,3,8,12,7,0,2] [] [] t194730 = true := by
  dsimp only [t194730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213565_ok,t213566_ok,t213567_ok]
  decide +kernel
def t194729 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(1666,p 0xa4a439ce)] [])
theorem t194729_ok : checkTreeNode 11 72 13 [1,5,4,12,3,8,0,7,0,2] [] [] t194729 = true := by
  decide +kernel
def t194728 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t194728_ok : checkTreeNode 11 72 13 [1,5,4,0,3,8,0,7,0,2] [12] [] t194728 = true := by
  decide +kernel
def t194727 : CertTree := (.conflictDup 5 7 7 9)
theorem t194727_ok : checkTreeNode 11 72 13 [1,5,4,0,3,12,7,8,11,2] [] [] t194727 = true := by
  decide +kernel
def t194726 : CertTree := (.conflictDup 1 4 7 10)
theorem t194726_ok : checkTreeNode 11 72 13 [1,5,4,12,3,0,7,8,11,2] [] [] t194726 = true := by
  decide +kernel
def t194725 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t194725_ok : checkTreeNode 11 72 13 [1,5,4,0,3,0,7,8,11,2] [12] [] t194725 = true := by
  decide +kernel
def t194724 : CertTree := (.conflictDup 4 6 8 10)
theorem t194724_ok : checkTreeNode 11 72 13 [1,5,4,0,3,11,7,8,12,2] [] [] t194724 = true := by
  decide +kernel
def t194723 : CertTree := (.conflictDup 3 5 6 8)
theorem t194723_ok : checkTreeNode 11 72 13 [1,5,4,12,3,11,7,8,0,2] [] [] t194723 = true := by
  decide +kernel
def t194722 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t194722_ok : checkTreeNode 11 72 13 [1,5,4,0,3,11,7,8,0,2] [12] [] t194722 = true := by
  decide +kernel
def t194721 : CertTree := (.branch false t213562 [(3,t213563),(7,t213564)])
theorem t194721_ok : checkTreeNode 11 72 13 [1,5,4,0,3,8,7,0,12,2] [] [] t194721 = true := by
  dsimp only [t194721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213562_ok,t213563_ok,t213564_ok]
  decide +kernel
def t194720 : CertTree := (.branch false t213559 [(3,t213560),(8,t213561)])
theorem t194720_ok : checkTreeNode 11 72 13 [1,5,4,0,3,8,7,12,0,2] [] [] t194720 = true := by
  dsimp only [t194720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213559_ok,t213560_ok,t213561_ok]
  decide +kernel
def t194719 : CertTree := (.conflictDup 3 5 5 7)
theorem t194719_ok : checkTreeNode 11 72 13 [1,5,4,12,3,8,7,0,0,2] [] [] t194719 = true := by
  decide +kernel
def t194718 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t194718_ok : checkTreeNode 11 72 13 [1,5,4,0,3,8,7,0,0,2] [12] [] t194718 = true := by
  decide +kernel
def t194515 : CertTree := (.branch false t213413 [(1,t213414),(2,t213415)])
theorem t194515_ok : checkTreeNode 11 72 13 [1,0,0,3,7,8,12,5,4,2] [] [] t194515 = true := by
  dsimp only [t194515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213413_ok,t213414_ok,t213415_ok]
  decide +kernel
def t194514 : CertTree := (.conflictDup 2 4 4 6)
theorem t194514_ok : checkTreeNode 11 72 13 [1,0,12,3,7,8,0,5,4,2] [] [] t194514 = true := by
  decide +kernel
def t194513 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194513_ok : checkTreeNode 11 72 13 [1,12,0,3,7,8,0,5,4,2] [] [] t194513 = true := by
  decide +kernel
def t194512 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t194512_ok : checkTreeNode 11 72 13 [1,0,0,3,7,8,0,5,4,2] [12] [] t194512 = true := by
  decide +kernel
def t194511 : CertTree := (.branch false t213410 [(1,t213411),(4,t213412)])
theorem t194511_ok : checkTreeNode 11 72 13 [1,0,7,3,0,8,12,5,4,2] [] [] t194511 = true := by
  dsimp only [t194511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213410_ok,t213411_ok,t213412_ok]
  decide +kernel
def t194510 : CertTree := (.branch false t213407 [(1,t213408),(6,t213409)])
theorem t194510_ok : checkTreeNode 11 72 13 [1,0,7,3,12,8,0,5,4,2] [] [] t194510 = true := by
  dsimp only [t194510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213407_ok,t213408_ok,t213409_ok]
  decide +kernel
def t194509 : CertTree := (.advance 0 2 t213406)
theorem t194509_ok : checkTreeNode 11 72 13 [1,12,7,3,0,8,0,5,4,2] [] [] t194509 = true := by
  dsimp only [t194509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213406_ok]
  decide +kernel
def t194508 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t194508_ok : checkTreeNode 11 72 13 [1,0,7,3,0,8,0,5,4,2] [12] [] t194508 = true := by
  decide +kernel
def t194507 : CertTree := (.branch false t213403 [(2,t213404),(4,t213405)])
theorem t194507_ok : checkTreeNode 11 72 13 [1,7,0,3,0,12,10,5,4,2] [] [] t194507 = true := by
  dsimp only [t194507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213403_ok,t213404_ok,t213405_ok]
  decide +kernel
def t194506 : CertTree := (.conflictDup 3 5 6 8)
theorem t194506_ok : checkTreeNode 11 72 13 [1,7,0,3,12,0,10,5,4,2] [] [] t194506 = true := by
  decide +kernel
def t194505 : CertTree := (.conflictDup 1 3 6 9)
theorem t194505_ok : checkTreeNode 11 72 13 [1,7,12,3,0,0,10,5,4,2] [] [] t194505 = true := by
  decide +kernel
def t194504 : CertTree := (.dual 10004 [(78,p 0xaa6494834618828c2),(310,p 0x99e31482c418820c2),(620,p 0x99a31482c418820c2),(310,p 0x89a31482c418820c2),(232,p 0xd34629020c6),(698,p 0x6962948)] [])
theorem t194504_ok : checkTreeNode 11 72 13 [1,7,0,3,0,0,10,5,4,2] [12] [] t194504 = true := by
  decide +kernel
def t194503 : CertTree := (.branch false t213400 [(2,t213401),(4,t213402)])
theorem t194503_ok : checkTreeNode 11 72 13 [1,7,0,3,0,10,12,5,4,2] [] [] t194503 = true := by
  dsimp only [t194503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213400_ok,t213401_ok,t213402_ok]
  decide +kernel
def t194502 : CertTree := (.branch false t213397 [(2,t213398),(6,t213399)])
theorem t194502_ok : checkTreeNode 11 72 13 [1,7,0,3,12,10,0,5,4,2] [] [] t194502 = true := by
  dsimp only [t194502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213397_ok,t213398_ok,t213399_ok]
  decide +kernel
def t194501 : CertTree := (.branch false t213394 [(4,t213395),(6,t213396)])
theorem t194501_ok : checkTreeNode 11 72 13 [1,7,12,3,0,10,0,5,4,2] [] [] t194501 = true := by
  dsimp only [t194501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213394_ok,t213395_ok,t213396_ok]
  decide +kernel
def t194500 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194500_ok : checkTreeNode 11 72 13 [1,7,0,3,0,10,0,5,4,2] [12] [] t194500 = true := by
  decide +kernel
def t194499 : CertTree := (.branch false t213391 [(2,t213392),(7,t213393)])
theorem t194499_ok : checkTreeNode 11 72 13 [1,9,0,3,8,7,5,0,4,2] [] [] t194499 = true := by
  dsimp only [t194499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213391_ok,t213392_ok,t213393_ok]
  decide +kernel
def t194498 : CertTree := (.branch false t213388 [(4,t213389),(7,t213390)])
theorem t194498_ok : checkTreeNode 11 72 13 [1,9,8,3,0,7,5,0,4,2] [] [] t194498 = true := by
  dsimp only [t194498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213388_ok,t213389_ok,t213390_ok]
  decide +kernel
def t194497 : CertTree := (.conflictDup 2 5 7 10)
theorem t194497_ok : checkTreeNode 11 72 13 [1,0,8,3,7,9,5,12,4,2] [] [] t194497 = true := by
  decide +kernel
def t194496 : CertTree := (.conflictDup 0 3 4 7)
theorem t194496_ok : checkTreeNode 11 72 13 [1,12,8,3,7,9,5,0,4,2] [] [] t194496 = true := by
  decide +kernel
def t194495 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194495_ok : checkTreeNode 11 72 13 [1,0,8,3,7,9,5,0,4,2] [12] [] t194495 = true := by
  decide +kernel
def t194494 : CertTree := (.conflictDup 5 7 7 10)
theorem t194494_ok : checkTreeNode 11 72 13 [1,8,0,3,7,12,5,11,4,2] [] [] t194494 = true := by
  decide +kernel
def t194493 : CertTree := (.conflictDup 2 4 7 9)
theorem t194493_ok : checkTreeNode 11 72 13 [1,8,12,3,7,0,5,11,4,2] [] [] t194493 = true := by
  decide +kernel
def t194492 : CertTree := (.branch false t213385 [(2,t213386),(5,t213387)])
theorem t194492_ok : checkTreeNode 11 72 13 [1,8,0,3,7,0,5,11,4,2] [12] [] t194492 = true := by
  dsimp only [t194492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213385_ok,t213386_ok,t213387_ok]
  decide +kernel
def t194491 : CertTree := (.conflictDup 4 6 7 10)
theorem t194491_ok : checkTreeNode 11 72 13 [1,8,0,3,7,11,5,12,4,2] [] [] t194491 = true := by
  decide +kernel
def t194490 : CertTree := (.conflictDup 1 4 4 7)
theorem t194490_ok : checkTreeNode 11 72 13 [1,8,12,3,7,11,5,0,4,2] [] [] t194490 = true := by
  decide +kernel
def t194489 : CertTree := (.branch false t213382 [(2,t213383),(7,t213384)])
theorem t194489_ok : checkTreeNode 11 72 13 [1,8,0,3,7,11,5,0,4,2] [12] [] t194489 = true := by
  dsimp only [t194489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213382_ok,t213383_ok,t213384_ok]
  decide +kernel
def t194488 : CertTree := (.conflictDup 0 4 6 10)
theorem t194488_ok : checkTreeNode 11 72 13 [1,8,11,3,7,0,5,12,4,2] [] [] t194488 = true := by
  decide +kernel
def t194487 : CertTree := (.conflictDup 1 3 4 6)
theorem t194487_ok : checkTreeNode 11 72 13 [1,8,11,3,7,12,5,0,4,2] [] [] t194487 = true := by
  decide +kernel
def t194486 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t194486_ok : checkTreeNode 11 72 13 [1,8,11,3,7,0,5,0,4,2] [12] [] t194486 = true := by
  decide +kernel
def t194485 : CertTree := (.conflictDup 2 5 7 10)
theorem t194485_ok : checkTreeNode 11 72 13 [1,0,7,3,8,9,5,12,4,2] [] [] t194485 = true := by
  decide +kernel
def t194484 : CertTree := (.conflictDup 1 4 4 7)
theorem t194484_ok : checkTreeNode 11 72 13 [1,12,7,3,8,9,5,0,4,2] [] [] t194484 = true := by
  decide +kernel
def t194483 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194483_ok : checkTreeNode 11 72 13 [1,0,7,3,8,9,5,0,4,2] [12] [] t194483 = true := by
  decide +kernel
def t194482 : CertTree := (.conflictDup 1 4 7 10)
theorem t194482_ok : checkTreeNode 11 72 13 [1,8,7,3,11,0,5,12,4,2] [] [] t194482 = true := by
  decide +kernel
def t194481 : CertTree := (.branch false t213380 [(7,t213381)])
theorem t194481_ok : checkTreeNode 11 72 13 [1,8,7,3,11,12,5,0,4,2] [] [] t194481 = true := by
  dsimp only [t194481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213380_ok,t213381_ok]
  decide +kernel
def t194480 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194480_ok : checkTreeNode 11 72 13 [1,8,7,3,11,0,5,0,4,2] [12] [] t194480 = true := by
  decide +kernel
def t194479 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t194479_ok : checkTreeNode 11 72 13 [1,7,0,3,10,9,5,12,4,2] [11] [] t194479 = true := by
  decide +kernel
def t194478 : CertTree := (.conflictDup 1 3 4 6)
theorem t194478_ok : checkTreeNode 11 72 13 [1,7,12,3,10,9,5,0,4,2] [11] [] t194478 = true := by
  decide +kernel
def t194477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194477_ok : checkTreeNode 11 72 13 [1,7,0,3,10,9,5,0,4,2] [12,11] [] t194477 = true := by
  decide +kernel
def t194476 : CertTree := (.conflictDup 0 3 7 10)
theorem t194476_ok : checkTreeNode 11 72 13 [1,7,10,3,0,9,5,12,4,2] [11] [] t194476 = true := by
  decide +kernel
def t194475 : CertTree := (.conflictDup 0 4 4 6)
theorem t194475_ok : checkTreeNode 11 72 13 [1,7,10,3,12,9,5,0,4,2] [11] [] t194475 = true := by
  decide +kernel
def t194474 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t194474_ok : checkTreeNode 11 72 13 [1,7,10,3,0,9,5,0,4,2] [12,11] [] t194474 = true := by
  decide +kernel
def t194473 : CertTree := (.branch false t213377 [(2,t213378),(5,t213379)])
theorem t194473_ok : checkTreeNode 11 72 13 [1,7,0,3,9,0,5,10,4,2] [11] [] t194473 = true := by
  dsimp only [t194473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213377_ok,t213378_ok,t213379_ok]
  decide +kernel
def t194472 : CertTree := (.branch false t213374 [(2,t213375),(7,t213376)])
theorem t194472_ok : checkTreeNode 11 72 13 [1,7,0,3,9,10,5,0,4,2] [11] [] t194472 = true := by
  dsimp only [t194472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213374_ok,t213375_ok,t213376_ok]
  decide +kernel
def t194471 : CertTree := (.branch false t213372 [(7,t213373)])
theorem t194471_ok : checkTreeNode 11 72 13 [1,7,9,3,11,10,5,0,4,2] [] [] t194471 = true := by
  dsimp only [t194471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213372_ok,t213373_ok]
  decide +kernel
def t165931 : CertTree := (.branch false t194735 [(3,t194736),(5,t194737)])
theorem t165931_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,8,7,11,2] [] [] t165931 = true := by
  dsimp only [t165931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194735_ok,t194736_ok,t194737_ok]
  decide +kernel
def t165930 : CertTree := (.branch false t194732 [(3,t194733),(8,t194734)])
theorem t165930_ok : checkTreeNode 11 72 12 [1,5,4,0,3,11,8,7,0,2] [] [] t165930 = true := by
  dsimp only [t165930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194732_ok,t194733_ok,t194734_ok]
  decide +kernel
def t165929 : CertTree := (.conflictDup 2 4 6 8)
theorem t165929_ok : checkTreeNode 11 72 12 [1,5,4,11,3,0,8,7,0,2] [] [] t165929 = true := by
  decide +kernel
def t165928 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t165928_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,8,7,0,2] [11] [] t165928 = true := by
  decide +kernel
def t165927 : CertTree := (.branch false t194728 [(3,t194729),(6,t194730),(8,t194731)])
theorem t165927_ok : checkTreeNode 11 72 12 [1,5,4,0,3,8,0,7,0,2] [] [] t165927 = true := by
  dsimp only [t165927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194728_ok,t194729_ok,t194730_ok,t194731_ok]
  decide +kernel
def t165926 : CertTree := (.branch false t194725 [(3,t194726),(5,t194727)])
theorem t165926_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,7,8,11,2] [] [] t165926 = true := by
  dsimp only [t165926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194725_ok,t194726_ok,t194727_ok]
  decide +kernel
def t165925 : CertTree := (.branch false t194722 [(3,t194723),(8,t194724)])
theorem t165925_ok : checkTreeNode 11 72 12 [1,5,4,0,3,11,7,8,0,2] [] [] t165925 = true := by
  dsimp only [t165925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194722_ok,t194723_ok,t194724_ok]
  decide +kernel
def t165924 : CertTree := (.conflictDup 2 4 6 8)
theorem t165924_ok : checkTreeNode 11 72 12 [1,5,4,11,3,0,7,8,0,2] [] [] t165924 = true := by
  decide +kernel
def t165923 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t165923_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,7,8,0,2] [11] [] t165923 = true := by
  decide +kernel
def t165922 : CertTree := (.branch false t194718 [(3,t194719),(7,t194720),(8,t194721)])
theorem t165922_ok : checkTreeNode 11 72 12 [1,5,4,0,3,8,7,0,0,2] [] [] t165922 = true := by
  dsimp only [t165922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194718_ok,t194719_ok,t194720_ok,t194721_ok]
  decide +kernel
def t165702 : CertTree := (.branch false t194512 [(1,t194513),(2,t194514),(6,t194515)])
theorem t165702_ok : checkTreeNode 11 72 12 [1,0,0,3,7,8,0,5,4,2] [] [] t165702 = true := by
  dsimp only [t165702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194512_ok,t194513_ok,t194514_ok,t194515_ok]
  decide +kernel
def t165701 : CertTree := (.branch false t194508 [(1,t194509),(4,t194510),(6,t194511)])
theorem t165701_ok : checkTreeNode 11 72 12 [1,0,7,3,0,8,0,5,4,2] [] [] t165701 = true := by
  dsimp only [t165701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194508_ok,t194509_ok,t194510_ok,t194511_ok]
  decide +kernel
def t165700 : CertTree := (.branch false t194504 [(2,t194505),(4,t194506),(5,t194507)])
theorem t165700_ok : checkTreeNode 11 72 12 [1,7,0,3,0,0,10,5,4,2] [] [] t165700 = true := by
  dsimp only [t165700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194504_ok,t194505_ok,t194506_ok,t194507_ok]
  decide +kernel
def t165699 : CertTree := (.branch false t194500 [(2,t194501),(4,t194502),(6,t194503)])
theorem t165699_ok : checkTreeNode 11 72 12 [1,7,0,3,0,10,0,5,4,2] [] [] t165699 = true := by
  dsimp only [t165699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194500_ok,t194501_ok,t194502_ok,t194503_ok]
  decide +kernel
def t165698 : CertTree := (.advance 5 7 t194499)
theorem t165698_ok : checkTreeNode 11 72 12 [1,9,0,3,8,7,5,0,4,2] [] [] t165698 = true := by
  dsimp only [t165698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194499_ok]
  decide +kernel
def t165697 : CertTree := (.advance 5 7 t194498)
theorem t165697_ok : checkTreeNode 11 72 12 [1,9,8,3,0,7,5,0,4,2] [] [] t165697 = true := by
  dsimp only [t165697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194498_ok]
  decide +kernel
def t165696 : CertTree := (.conflictDup 3 5 7 9)
theorem t165696_ok : checkTreeNode 11 72 12 [1,8,0,3,11,7,5,10,4,2] [] [] t165696 = true := by
  decide +kernel
def t165695 : CertTree := (.conflictDup 2 4 7 9)
theorem t165695_ok : checkTreeNode 11 72 12 [1,8,11,3,0,7,5,10,4,2] [] [] t165695 = true := by
  decide +kernel
def t165694 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t165694_ok : checkTreeNode 11 72 12 [1,8,0,3,0,7,5,10,4,2] [11] [] t165694 = true := by
  decide +kernel
def t165693 : CertTree := (.conflictDup 4 6 7 10)
theorem t165693_ok : checkTreeNode 11 72 12 [1,8,0,3,10,7,5,11,4,2] [] [] t165693 = true := by
  decide +kernel
def t165692 : CertTree := (.conflictDup 1 4 4 7)
theorem t165692_ok : checkTreeNode 11 72 12 [1,8,11,3,10,7,5,0,4,2] [] [] t165692 = true := by
  decide +kernel
def t165691 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t165691_ok : checkTreeNode 11 72 12 [1,8,0,3,10,7,5,0,4,2] [11] [] t165691 = true := by
  decide +kernel
def t165690 : CertTree := (.conflictDup 0 4 6 10)
theorem t165690_ok : checkTreeNode 11 72 12 [1,8,10,3,0,7,5,11,4,2] [] [] t165690 = true := by
  decide +kernel
def t165689 : CertTree := (.conflictDup 1 3 4 6)
theorem t165689_ok : checkTreeNode 11 72 12 [1,8,10,3,11,7,5,0,4,2] [] [] t165689 = true := by
  decide +kernel
def t165688 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72902946)] [])
theorem t165688_ok : checkTreeNode 11 72 12 [1,8,10,3,0,7,5,0,4,2] [11] [] t165688 = true := by
  decide +kernel
def t165687 : CertTree := (.conflictDup 4 6 7 9)
theorem t165687_ok : checkTreeNode 11 72 12 [1,0,9,3,7,8,5,11,4,2] [] [] t165687 = true := by
  decide +kernel
def t165686 : CertTree := (.conflictDup 1 3 4 7)
theorem t165686_ok : checkTreeNode 11 72 12 [1,11,9,3,7,8,5,0,4,2] [] [] t165686 = true := by
  decide +kernel
def t165685 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165685_ok : checkTreeNode 11 72 12 [1,0,9,3,7,8,5,0,4,2] [11] [] t165685 = true := by
  decide +kernel
def t165684 : CertTree := (.branch false t194495 [(1,t194496),(7,t194497)])
theorem t165684_ok : checkTreeNode 11 72 12 [1,0,8,3,7,9,5,0,4,2] [] [] t165684 = true := by
  dsimp only [t165684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194495_ok,t194496_ok,t194497_ok]
  decide +kernel
def t165683 : CertTree := (.branch false t194492 [(2,t194493),(5,t194494)])
theorem t165683_ok : checkTreeNode 11 72 12 [1,8,0,3,7,0,5,11,4,2] [] [] t165683 = true := by
  dsimp only [t165683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194492_ok,t194493_ok,t194494_ok]
  decide +kernel
def t165682 : CertTree := (.branch false t194489 [(2,t194490),(7,t194491)])
theorem t165682_ok : checkTreeNode 11 72 12 [1,8,0,3,7,11,5,0,4,2] [] [] t165682 = true := by
  dsimp only [t165682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194489_ok,t194490_ok,t194491_ok]
  decide +kernel
def t165681 : CertTree := (.branch false t194486 [(5,t194487),(7,t194488)])
theorem t165681_ok : checkTreeNode 11 72 12 [1,8,11,3,7,0,5,0,4,2] [] [] t165681 = true := by
  dsimp only [t165681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194486_ok,t194487_ok,t194488_ok]
  decide +kernel
def t165680 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t165680_ok : checkTreeNode 11 72 12 [1,8,0,3,7,0,5,0,4,2] [11] [] t165680 = true := by
  decide +kernel
def t165679 : CertTree := (.conflictDup 4 6 7 10)
theorem t165679_ok : checkTreeNode 11 72 12 [1,0,7,3,9,8,5,11,4,2] [] [] t165679 = true := by
  decide +kernel
def t165678 : CertTree := (.conflictDup 0 4 4 7)
theorem t165678_ok : checkTreeNode 11 72 12 [1,11,7,3,9,8,5,0,4,2] [] [] t165678 = true := by
  decide +kernel
def t165677 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165677_ok : checkTreeNode 11 72 12 [1,0,7,3,9,8,5,0,4,2] [11] [] t165677 = true := by
  decide +kernel
def t165676 : CertTree := (.branch false t194483 [(1,t194484),(7,t194485)])
theorem t165676_ok : checkTreeNode 11 72 12 [1,0,7,3,8,9,5,0,4,2] [] [] t165676 = true := by
  dsimp only [t165676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194483_ok,t194484_ok,t194485_ok]
  decide +kernel
def t165675 : CertTree := (.conflictDup 1 3 7 9)
theorem t165675_ok : checkTreeNode 11 72 12 [1,8,7,3,0,0,5,11,4,2] [] [] t165675 = true := by
  decide +kernel
def t165674 : CertTree := (.conflictDup 0 3 5 7)
theorem t165674_ok : checkTreeNode 11 72 12 [1,8,7,3,0,11,5,0,4,2] [] [] t165674 = true := by
  decide +kernel
def t165673 : CertTree := (.branch false t194480 [(5,t194481),(7,t194482)])
theorem t165673_ok : checkTreeNode 11 72 12 [1,8,7,3,11,0,5,0,4,2] [] [] t165673 = true := by
  dsimp only [t165673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194480_ok,t194481_ok,t194482_ok]
  decide +kernel
def t165672 : CertTree := (.dual 10003 [(53,p 0x2a520e4cf1ca40e51862883142),(263,p 0xa9483913c62903146),(947,p 0xa9483913c62902946),(53,p 0xa9283913c62902946),(263,p 0x14840f3462902946),(158,p 0x1a294a),(316,p 0x318c)] [])
theorem t165672_ok : checkTreeNode 11 72 12 [1,8,7,3,0,0,5,0,4,2] [11] [] t165672 = true := by
  decide +kernel
def t165671 : CertTree := (.conflictDup 3 6 6 10)
theorem t165671_ok : checkTreeNode 11 72 12 [1,7,0,3,10,9,5,11,4,2] [] [] t165671 = true := by
  decide +kernel
def t165670 : CertTree := (.conflictDup 2 4 5 7)
theorem t165670_ok : checkTreeNode 11 72 12 [1,7,11,3,10,9,5,0,4,2] [] [] t165670 = true := by
  decide +kernel
def t165669 : CertTree := (.branch false t194477 [(2,t194478),(7,t194479)])
theorem t165669_ok : checkTreeNode 11 72 12 [1,7,0,3,10,9,5,0,4,2] [11] [] t165669 = true := by
  dsimp only [t165669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194477_ok,t194478_ok,t194479_ok]
  decide +kernel
def t165668 : CertTree := (.conflictDup 1 3 7 10)
theorem t165668_ok : checkTreeNode 11 72 12 [1,7,10,3,0,9,5,11,4,2] [] [] t165668 = true := by
  decide +kernel
def t165667 : CertTree := (.conflictDup 3 5 5 7)
theorem t165667_ok : checkTreeNode 11 72 12 [1,7,10,3,11,9,5,0,4,2] [] [] t165667 = true := by
  decide +kernel
def t165666 : CertTree := (.branch false t194474 [(4,t194475),(7,t194476)])
theorem t165666_ok : checkTreeNode 11 72 12 [1,7,10,3,0,9,5,0,4,2] [11] [] t165666 = true := by
  dsimp only [t165666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194474_ok,t194475_ok,t194476_ok]
  decide +kernel
def t165665 : CertTree := (.conflictDup 5 7 7 10)
theorem t165665_ok : checkTreeNode 11 72 12 [1,7,0,3,9,11,5,10,4,2] [] [] t165665 = true := by
  decide +kernel
def t165664 : CertTree := (.conflictDup 2 4 7 9)
theorem t165664_ok : checkTreeNode 11 72 12 [1,7,11,3,9,0,5,10,4,2] [] [] t165664 = true := by
  decide +kernel
def t165663 : CertTree := (.advance 3 5 t194473)
theorem t165663_ok : checkTreeNode 11 72 12 [1,7,0,3,9,0,5,10,4,2] [11] [] t165663 = true := by
  dsimp only [t165663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194473_ok]
  decide +kernel
def t165662 : CertTree := (.conflictDup 5 7 7 9)
theorem t165662_ok : checkTreeNode 11 72 12 [1,7,0,3,9,10,5,11,4,2] [] [] t165662 = true := by
  decide +kernel
def t165661 : CertTree := (.conflictDup 0 3 4 6)
theorem t165661_ok : checkTreeNode 11 72 12 [1,7,11,3,9,10,5,0,4,2] [] [] t165661 = true := by
  decide +kernel
def t165660 : CertTree := (.advance 3 5 t194472)
theorem t165660_ok : checkTreeNode 11 72 12 [1,7,0,3,9,10,5,0,4,2] [11] [] t165660 = true := by
  dsimp only [t165660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194472_ok]
  decide +kernel
def t165659 : CertTree := (.conflictDup 1 3 7 10)
theorem t165659_ok : checkTreeNode 11 72 12 [1,7,10,3,9,0,5,11,4,2] [] [] t165659 = true := by
  decide +kernel
def t165658 : CertTree := (.conflictDup 1 4 4 6)
theorem t165658_ok : checkTreeNode 11 72 12 [1,7,10,3,9,11,5,0,4,2] [] [] t165658 = true := by
  decide +kernel
def t165657 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165657_ok : checkTreeNode 11 72 12 [1,7,10,3,9,0,5,0,4,2] [11] [] t165657 = true := by
  decide +kernel
def t165656 : CertTree := (.conflictDup 0 3 7 10)
theorem t165656_ok : checkTreeNode 11 72 12 [1,7,9,3,0,10,5,11,4,2] [] [] t165656 = true := by
  decide +kernel
def t165655 : CertTree := (.advance 2 4 t194471)
theorem t165655_ok : checkTreeNode 11 72 12 [1,7,9,3,11,10,5,0,4,2] [] [] t165655 = true := by
  dsimp only [t165655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194471_ok]
  decide +kernel
def t165654 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t165654_ok : checkTreeNode 11 72 12 [1,7,9,3,0,10,5,0,4,2] [11] [] t165654 = true := by
  decide +kernel
def t165653 : CertTree := (.conflictDup 0 3 7 10)
theorem t165653_ok : checkTreeNode 11 72 12 [1,7,9,3,10,0,5,11,4,2] [] [] t165653 = true := by
  decide +kernel
def t165652 : CertTree := (.conflictDup 1 3 5 7)
theorem t165652_ok : checkTreeNode 11 72 12 [1,7,9,3,10,11,5,0,4,2] [] [] t165652 = true := by
  decide +kernel
def t165651 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165651_ok : checkTreeNode 11 72 12 [1,7,9,3,10,0,5,0,4,2] [11] [] t165651 = true := by
  decide +kernel
def t129287 : CertTree := (.branch false t165928 [(3,t165929),(5,t165930),(8,t165931)])
theorem t129287_ok : checkTreeNode 11 72 11 [1,5,4,0,3,0,8,7,0,2] [] [] t129287 = true := by
  dsimp only [t129287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165928_ok,t165929_ok,t165930_ok,t165931_ok]
  decide +kernel
def t129286 : CertTree := (.advance 4 6 t165927)
theorem t129286_ok : checkTreeNode 11 72 11 [1,5,4,0,3,8,0,7,0,2] [] [] t129286 = true := by
  dsimp only [t129286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165927_ok]
  decide +kernel
def t129285 : CertTree := (.branch false t165923 [(3,t165924),(5,t165925),(8,t165926)])
theorem t129285_ok : checkTreeNode 11 72 11 [1,5,4,0,3,0,7,8,0,2] [] [] t129285 = true := by
  dsimp only [t129285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165923_ok,t165924_ok,t165925_ok,t165926_ok]
  decide +kernel
def t129284 : CertTree := (.advance 4 6 t165922)
theorem t129284_ok : checkTreeNode 11 72 11 [1,5,4,0,3,8,7,0,0,2] [] [] t129284 = true := by
  dsimp only [t129284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165922_ok]
  decide +kernel
def t129117 : CertTree := (.advance 7 10 t165702)
theorem t129117_ok : checkTreeNode 11 72 11 [1,0,0,3,7,8,0,5,4,2] [] [] t129117 = true := by
  dsimp only [t129117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165702_ok]
  decide +kernel
def t129116 : CertTree := (.advance 7 10 t165701)
theorem t129116_ok : checkTreeNode 11 72 11 [1,0,7,3,0,8,0,5,4,2] [] [] t129116 = true := by
  dsimp only [t129116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165701_ok]
  decide +kernel
def t129115 : CertTree := (.advance 7 10 t165700)
theorem t129115_ok : checkTreeNode 11 72 11 [1,7,0,3,0,0,10,5,4,2] [] [] t129115 = true := by
  dsimp only [t129115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165700_ok]
  decide +kernel
def t129114 : CertTree := (.advance 7 10 t165699)
theorem t129114_ok : checkTreeNode 11 72 11 [1,7,0,3,0,10,0,5,4,2] [] [] t129114 = true := by
  dsimp only [t129114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165699_ok]
  decide +kernel
def t129113 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t129113_ok : checkTreeNode 11 72 11 [1,7,0,3,10,0,0,5,4,2] [] [] t129113 = true := by
  decide +kernel
def t129112 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t129112_ok : checkTreeNode 11 72 11 [1,7,10,3,0,0,0,5,4,2] [] [] t129112 = true := by
  decide +kernel
def t129111 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t129111_ok : checkTreeNode 11 72 11 [1,7,0,3,0,0,0,5,4,2] [10] [] t129111 = true := by
  decide +kernel
def t129110 : CertTree := (.advance 3 5 t165698)
theorem t129110_ok : checkTreeNode 11 72 11 [1,9,0,3,8,7,5,0,4,2] [] [] t129110 = true := by
  dsimp only [t129110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165698_ok]
  decide +kernel
def t129109 : CertTree := (.conflictDup 3 5 7 9)
theorem t129109_ok : checkTreeNode 11 72 11 [1,0,8,3,10,7,5,9,4,2] [] [] t129109 = true := by
  decide +kernel
def t129108 : CertTree := (.conflictDup 1 3 6 9)
theorem t129108_ok : checkTreeNode 11 72 11 [1,10,8,3,0,7,5,9,4,2] [] [] t129108 = true := by
  decide +kernel
def t129107 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129107_ok : checkTreeNode 11 72 11 [1,0,8,3,0,7,5,9,4,2] [10] [] t129107 = true := by
  decide +kernel
def t129106 : CertTree := (.advance 2 4 t165697)
theorem t129106_ok : checkTreeNode 11 72 11 [1,9,8,3,0,7,5,0,4,2] [] [] t129106 = true := by
  dsimp only [t129106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165697_ok]
  decide +kernel
def t129105 : CertTree := (.branch false t165694 [(2,t165695),(4,t165696)])
theorem t129105_ok : checkTreeNode 11 72 11 [1,8,0,3,0,7,5,10,4,2] [] [] t129105 = true := by
  dsimp only [t129105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165694_ok,t165695_ok,t165696_ok]
  decide +kernel
def t129104 : CertTree := (.branch false t165691 [(2,t165692),(7,t165693)])
theorem t129104_ok : checkTreeNode 11 72 11 [1,8,0,3,10,7,5,0,4,2] [] [] t129104 = true := by
  dsimp only [t129104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165691_ok,t165692_ok,t165693_ok]
  decide +kernel
def t129103 : CertTree := (.branch false t165688 [(4,t165689),(7,t165690)])
theorem t129103_ok : checkTreeNode 11 72 11 [1,8,10,3,0,7,5,0,4,2] [] [] t129103 = true := by
  dsimp only [t129103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165688_ok,t165689_ok,t165690_ok]
  decide +kernel
def t129102 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t129102_ok : checkTreeNode 11 72 11 [1,8,0,3,0,7,5,0,4,2] [10] [] t129102 = true := by
  decide +kernel
def t129101 : CertTree := (.branch false t165685 [(1,t165686),(7,t165687)])
theorem t129101_ok : checkTreeNode 11 72 11 [1,0,9,3,7,8,5,0,4,2] [] [] t129101 = true := by
  dsimp only [t129101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165685_ok,t165686_ok,t165687_ok]
  decide +kernel
def t129100 : CertTree := (.advance 2 4 t165684)
theorem t129100_ok : checkTreeNode 11 72 11 [1,0,8,3,7,9,5,0,4,2] [] [] t129100 = true := by
  dsimp only [t129100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165684_ok]
  decide +kernel
def t129099 : CertTree := (.branch false t165680 [(2,t165681),(5,t165682),(7,t165683)])
theorem t129099_ok : checkTreeNode 11 72 11 [1,8,0,3,7,0,5,0,4,2] [] [] t129099 = true := by
  dsimp only [t129099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165680_ok,t165681_ok,t165682_ok,t165683_ok]
  decide +kernel
def t129098 : CertTree := (.branch false t165677 [(1,t165678),(7,t165679)])
theorem t129098_ok : checkTreeNode 11 72 11 [1,0,7,3,9,8,5,0,4,2] [] [] t129098 = true := by
  dsimp only [t129098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165677_ok,t165678_ok,t165679_ok]
  decide +kernel
def t129097 : CertTree := (.advance 3 5 t165676)
theorem t129097_ok : checkTreeNode 11 72 11 [1,0,7,3,8,9,5,0,4,2] [] [] t129097 = true := by
  dsimp only [t129097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165676_ok]
  decide +kernel
def t129096 : CertTree := (.branch false t165672 [(4,t165673),(5,t165674),(7,t165675)])
theorem t129096_ok : checkTreeNode 11 72 11 [1,8,7,3,0,0,5,0,4,2] [] [] t129096 = true := by
  dsimp only [t129096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165672_ok,t165673_ok,t165674_ok,t165675_ok]
  decide +kernel
def t129095 : CertTree := (.conflictDup 5 7 7 10)
theorem t129095_ok : checkTreeNode 11 72 11 [1,7,0,3,0,10,5,9,4,2] [] [] t129095 = true := by
  decide +kernel
def t129094 : CertTree := (.conflictDup 3 5 7 9)
theorem t129094_ok : checkTreeNode 11 72 11 [1,7,0,3,10,0,5,9,4,2] [] [] t129094 = true := by
  decide +kernel
def t129093 : CertTree := (.conflictDup 2 4 7 9)
theorem t129093_ok : checkTreeNode 11 72 11 [1,7,10,3,0,0,5,9,4,2] [] [] t129093 = true := by
  decide +kernel
def t129092 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t129092_ok : checkTreeNode 11 72 11 [1,7,0,3,0,0,5,9,4,2] [10] [] t129092 = true := by
  decide +kernel
def t129091 : CertTree := (.conflictDup 5 7 7 9)
theorem t129091_ok : checkTreeNode 11 72 11 [1,7,0,3,0,9,5,10,4,2] [] [] t129091 = true := by
  decide +kernel
def t129090 : CertTree := (.branch false t165669 [(2,t165670),(7,t165671)])
theorem t129090_ok : checkTreeNode 11 72 11 [1,7,0,3,10,9,5,0,4,2] [] [] t129090 = true := by
  dsimp only [t129090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165669_ok,t165670_ok,t165671_ok]
  decide +kernel
def t129089 : CertTree := (.branch false t165666 [(4,t165667),(7,t165668)])
theorem t129089_ok : checkTreeNode 11 72 11 [1,7,10,3,0,9,5,0,4,2] [] [] t129089 = true := by
  dsimp only [t129089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165666_ok,t165667_ok,t165668_ok]
  decide +kernel
def t129088 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t129088_ok : checkTreeNode 11 72 11 [1,7,0,3,0,9,5,0,4,2] [10] [] t129088 = true := by
  decide +kernel
def t129087 : CertTree := (.branch false t165663 [(2,t165664),(5,t165665)])
theorem t129087_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,5,10,4,2] [] [] t129087 = true := by
  dsimp only [t129087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165663_ok,t165664_ok,t165665_ok]
  decide +kernel
def t129086 : CertTree := (.branch false t165660 [(2,t165661),(7,t165662)])
theorem t129086_ok : checkTreeNode 11 72 11 [1,7,0,3,9,10,5,0,4,2] [] [] t129086 = true := by
  dsimp only [t129086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165660_ok,t165661_ok,t165662_ok]
  decide +kernel
def t129085 : CertTree := (.branch false t165657 [(5,t165658),(7,t165659)])
theorem t129085_ok : checkTreeNode 11 72 11 [1,7,10,3,9,0,5,0,4,2] [] [] t129085 = true := by
  dsimp only [t129085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165657_ok,t165658_ok,t165659_ok]
  decide +kernel
def t129084 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t129084_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,5,0,4,2] [10] [] t129084 = true := by
  decide +kernel
def t129083 : CertTree := (.conflictDup 1 3 7 10)
theorem t129083_ok : checkTreeNode 11 72 11 [1,7,9,3,0,0,5,10,4,2] [] [] t129083 = true := by
  decide +kernel
def t129082 : CertTree := (.branch false t165654 [(4,t165655),(7,t165656)])
theorem t129082_ok : checkTreeNode 11 72 11 [1,7,9,3,0,10,5,0,4,2] [] [] t129082 = true := by
  dsimp only [t129082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165654_ok,t165655_ok,t165656_ok]
  decide +kernel
def t129081 : CertTree := (.branch false t165651 [(5,t165652),(7,t165653)])
theorem t129081_ok : checkTreeNode 11 72 11 [1,7,9,3,10,0,5,0,4,2] [] [] t129081 = true := by
  dsimp only [t129081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165651_ok,t165652_ok,t165653_ok]
  decide +kernel
def t129080 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t129080_ok : checkTreeNode 11 72 11 [1,7,9,3,0,0,5,0,4,2] [10] [] t129080 = true := by
  decide +kernel
def t89718 : CertTree := (.advance 0 3 t129287)
theorem t89718_ok : checkTreeNode 11 72 10 [1,5,4,0,3,0,8,7,0,2] [] [] t89718 = true := by
  dsimp only [t89718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129287_ok]
  decide +kernel
def t89717 : CertTree := (.advance 0 3 t129286)
theorem t89717_ok : checkTreeNode 11 72 10 [1,5,4,0,3,8,0,7,0,2] [] [] t89717 = true := by
  dsimp only [t89717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129286_ok]
  decide +kernel
def t89716 : CertTree := (.advance 0 3 t129285)
theorem t89716_ok : checkTreeNode 11 72 10 [1,5,4,0,3,0,7,8,0,2] [] [] t89716 = true := by
  dsimp only [t89716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129285_ok]
  decide +kernel
def t89715 : CertTree := (.advance 0 3 t129284)
theorem t89715_ok : checkTreeNode 11 72 10 [1,5,4,0,3,8,7,0,0,2] [] [] t89715 = true := by
  dsimp only [t89715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129284_ok]
  decide +kernel
def t89571 : CertTree := (.advance 3 5 t129117)
theorem t89571_ok : checkTreeNode 11 72 10 [1,0,0,3,7,8,0,5,4,2] [] [] t89571 = true := by
  dsimp only [t89571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129117_ok]
  decide +kernel
def t89570 : CertTree := (.advance 2 4 t129116)
theorem t89570_ok : checkTreeNode 11 72 10 [1,0,7,3,0,8,0,5,4,2] [] [] t89570 = true := by
  dsimp only [t89570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129116_ok]
  decide +kernel
def t89569 : CertTree := (.branch false t129111 [(2,t129112),(4,t129113),(5,t129114),(6,t129115)])
theorem t89569_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,0,5,4,2] [] [] t89569 = true := by
  dsimp only [t89569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129111_ok,t129112_ok,t129113_ok,t129114_ok,t129115_ok]
  decide +kernel
def t89568 : CertTree := (.conflictDup 4 6 7 10)
theorem t89568_ok : checkTreeNode 11 72 10 [1,0,0,3,8,7,5,9,4,2] [] [] t89568 = true := by
  decide +kernel
def t89567 : CertTree := (.conflictDup 2 4 5 7)
theorem t89567_ok : checkTreeNode 11 72 10 [1,0,9,3,8,7,5,0,4,2] [] [] t89567 = true := by
  decide +kernel
def t89566 : CertTree := (.advance 0 2 t129110)
theorem t89566_ok : checkTreeNode 11 72 10 [1,9,0,3,8,7,5,0,4,2] [] [] t89566 = true := by
  dsimp only [t89566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129110_ok]
  decide +kernel
def t89565 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t89565_ok : checkTreeNode 11 72 10 [1,0,0,3,8,7,5,0,4,2] [9] [] t89565 = true := by
  decide +kernel
def t89564 : CertTree := (.branch false t129107 [(1,t129108),(4,t129109)])
theorem t89564_ok : checkTreeNode 11 72 10 [1,0,8,3,0,7,5,9,4,2] [] [] t89564 = true := by
  dsimp only [t89564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129107_ok,t129108_ok,t129109_ok]
  decide +kernel
def t89563 : CertTree := (.conflictDup 3 5 5 7)
theorem t89563_ok : checkTreeNode 11 72 10 [1,0,8,3,9,7,5,0,4,2] [] [] t89563 = true := by
  decide +kernel
def t89562 : CertTree := (.advance 0 2 t129106)
theorem t89562_ok : checkTreeNode 11 72 10 [1,9,8,3,0,7,5,0,4,2] [] [] t89562 = true := by
  dsimp only [t89562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129106_ok]
  decide +kernel
def t89561 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t89561_ok : checkTreeNode 11 72 10 [1,0,8,3,0,7,5,0,4,2] [9] [] t89561 = true := by
  decide +kernel
def t89560 : CertTree := (.branch false t129102 [(2,t129103),(4,t129104),(7,t129105)])
theorem t89560_ok : checkTreeNode 11 72 10 [1,8,0,3,0,7,5,0,4,2] [] [] t89560 = true := by
  dsimp only [t89560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129102_ok,t129103_ok,t129104_ok,t129105_ok]
  decide +kernel
def t89559 : CertTree := (.conflictDup 5 7 7 10)
theorem t89559_ok : checkTreeNode 11 72 10 [1,0,0,3,7,9,5,8,4,2] [] [] t89559 = true := by
  decide +kernel
def t89558 : CertTree := (.conflictDup 2 4 7 9)
theorem t89558_ok : checkTreeNode 11 72 10 [1,0,9,3,7,0,5,8,4,2] [] [] t89558 = true := by
  decide +kernel
def t89557 : CertTree := (.conflictDup 0 2 3 5)
theorem t89557_ok : checkTreeNode 11 72 10 [1,9,0,3,7,0,5,8,4,2] [] [] t89557 = true := by
  decide +kernel
def t89556 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t89556_ok : checkTreeNode 11 72 10 [1,0,0,3,7,0,5,8,4,2] [9] [] t89556 = true := by
  decide +kernel
def t89555 : CertTree := (.conflictDup 4 6 7 10)
theorem t89555_ok : checkTreeNode 11 72 10 [1,0,0,3,7,8,5,9,4,2] [] [] t89555 = true := by
  decide +kernel
def t89554 : CertTree := (.advance 3 5 t129101)
theorem t89554_ok : checkTreeNode 11 72 10 [1,0,9,3,7,8,5,0,4,2] [] [] t89554 = true := by
  dsimp only [t89554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129101_ok]
  decide +kernel
def t89553 : CertTree := (.conflictDup 0 2 3 5)
theorem t89553_ok : checkTreeNode 11 72 10 [1,9,0,3,7,8,5,0,4,2] [] [] t89553 = true := by
  decide +kernel
def t89552 : CertTree := (.dual 9998 [(417,p 0x2a520e290614828941079a3082),(416,p 0x1529071283094147962882)] [])
theorem t89552_ok : checkTreeNode 11 72 10 [1,0,0,3,7,8,5,0,4,2] [9] [] t89552 = true := by
  decide +kernel
def t89551 : CertTree := (.conflictDup 2 5 6 9)
theorem t89551_ok : checkTreeNode 11 72 10 [1,0,8,3,7,0,5,9,4,2] [] [] t89551 = true := by
  decide +kernel
def t89550 : CertTree := (.advance 3 5 t129100)
theorem t89550_ok : checkTreeNode 11 72 10 [1,0,8,3,7,9,5,0,4,2] [] [] t89550 = true := by
  dsimp only [t89550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129100_ok]
  decide +kernel
def t89549 : CertTree := (.conflictDup 0 2 3 5)
theorem t89549_ok : checkTreeNode 11 72 10 [1,9,8,3,7,0,5,0,4,2] [] [] t89549 = true := by
  decide +kernel
def t89548 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t89548_ok : checkTreeNode 11 72 10 [1,0,8,3,7,0,5,0,4,2] [9] [] t89548 = true := by
  decide +kernel
def t89547 : CertTree := (.advance 3 5 t129099)
theorem t89547_ok : checkTreeNode 11 72 10 [1,8,0,3,7,0,5,0,4,2] [] [] t89547 = true := by
  dsimp only [t89547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129099_ok]
  decide +kernel
def t89546 : CertTree := (.conflictDup 5 7 7 10)
theorem t89546_ok : checkTreeNode 11 72 10 [1,0,7,3,0,9,5,8,4,2] [] [] t89546 = true := by
  decide +kernel
def t89545 : CertTree := (.conflictDup 3 5 7 9)
theorem t89545_ok : checkTreeNode 11 72 10 [1,0,7,3,9,0,5,8,4,2] [] [] t89545 = true := by
  decide +kernel
def t89544 : CertTree := (.conflictDup 1 4 6 10)
theorem t89544_ok : checkTreeNode 11 72 10 [1,9,7,3,0,0,5,8,4,2] [] [] t89544 = true := by
  decide +kernel
def t89543 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t89543_ok : checkTreeNode 11 72 10 [1,0,7,3,0,0,5,8,4,2] [9] [] t89543 = true := by
  decide +kernel
def t89542 : CertTree := (.conflictDup 5 7 7 9)
theorem t89542_ok : checkTreeNode 11 72 10 [1,0,7,3,0,8,5,9,4,2] [] [] t89542 = true := by
  decide +kernel
def t89541 : CertTree := (.advance 2 4 t129098)
theorem t89541_ok : checkTreeNode 11 72 10 [1,0,7,3,9,8,5,0,4,2] [] [] t89541 = true := by
  dsimp only [t89541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129098_ok]
  decide +kernel
def t89540 : CertTree := (.conflictDup 0 2 2 4)
theorem t89540_ok : checkTreeNode 11 72 10 [1,9,7,3,0,8,5,0,4,2] [] [] t89540 = true := by
  decide +kernel
def t89539 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t89539_ok : checkTreeNode 11 72 10 [1,0,7,3,0,8,5,0,4,2] [9] [] t89539 = true := by
  decide +kernel
def t89538 : CertTree := (.conflictDup 2 5 6 9)
theorem t89538_ok : checkTreeNode 11 72 10 [1,0,7,3,8,0,5,9,4,2] [] [] t89538 = true := by
  decide +kernel
def t89537 : CertTree := (.advance 2 4 t129097)
theorem t89537_ok : checkTreeNode 11 72 10 [1,0,7,3,8,9,5,0,4,2] [] [] t89537 = true := by
  dsimp only [t89537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129097_ok]
  decide +kernel
def t89536 : CertTree := (.conflictDup 0 2 2 4)
theorem t89536_ok : checkTreeNode 11 72 10 [1,9,7,3,8,0,5,0,4,2] [] [] t89536 = true := by
  decide +kernel
def t89535 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t89535_ok : checkTreeNode 11 72 10 [1,0,7,3,8,0,5,0,4,2] [9] [] t89535 = true := by
  decide +kernel
def t89534 : CertTree := (.advance 2 4 t129096)
theorem t89534_ok : checkTreeNode 11 72 10 [1,8,7,3,0,0,5,0,4,2] [] [] t89534 = true := by
  dsimp only [t89534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129096_ok]
  decide +kernel
def t89533 : CertTree := (.branch false t129092 [(2,t129093),(4,t129094),(5,t129095)])
theorem t89533_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,5,9,4,2] [] [] t89533 = true := by
  dsimp only [t89533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129092_ok,t129093_ok,t129094_ok,t129095_ok]
  decide +kernel
def t89532 : CertTree := (.branch false t129088 [(2,t129089),(4,t129090),(7,t129091)])
theorem t89532_ok : checkTreeNode 11 72 10 [1,7,0,3,0,9,5,0,4,2] [] [] t89532 = true := by
  dsimp only [t89532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129088_ok,t129089_ok,t129090_ok,t129091_ok]
  decide +kernel
def t89531 : CertTree := (.branch false t129084 [(2,t129085),(5,t129086),(7,t129087)])
theorem t89531_ok : checkTreeNode 11 72 10 [1,7,0,3,9,0,5,0,4,2] [] [] t89531 = true := by
  dsimp only [t89531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129084_ok,t129085_ok,t129086_ok,t129087_ok]
  decide +kernel
def t89530 : CertTree := (.branch false t129080 [(4,t129081),(5,t129082),(7,t129083)])
theorem t89530_ok : checkTreeNode 11 72 10 [1,7,9,3,0,0,5,0,4,2] [] [] t89530 = true := by
  dsimp only [t89530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129080_ok,t129081_ok,t129082_ok,t129083_ok]
  decide +kernel
def t89529 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t89529_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,5,0,4,2] [9] [] t89529 = true := by
  decide +kernel
def t53972 : CertTree := (.conflictDup 0 3 8 10)
theorem t53972_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,0,7,8,2] [] [] t53972 = true := by
  decide +kernel
def t53971 : CertTree := (.advance 1 3 t89718)
theorem t53971_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,8,7,0,2] [] [] t53971 = true := by
  dsimp only [t53971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89718_ok]
  decide +kernel
def t53970 : CertTree := (.advance 1 3 t89717)
theorem t53970_ok : checkTreeNode 11 72 9 [1,5,4,0,3,8,0,7,0,2] [] [] t53970 = true := by
  dsimp only [t53970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89717_ok]
  decide +kernel
def t53969 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t53969_ok : checkTreeNode 11 72 9 [1,5,4,8,3,0,0,7,0,2] [] [] t53969 = true := by
  decide +kernel
def t53968 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t53968_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,0,7,0,2] [8] [] t53968 = true := by
  decide +kernel
def t53967 : CertTree := (.conflictDup 0 3 8 10)
theorem t53967_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,7,0,8,2] [] [] t53967 = true := by
  decide +kernel
def t53966 : CertTree := (.advance 1 3 t89716)
theorem t53966_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,7,8,0,2] [] [] t53966 = true := by
  dsimp only [t53966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89716_ok]
  decide +kernel
def t53965 : CertTree := (.advance 1 3 t89715)
theorem t53965_ok : checkTreeNode 11 72 9 [1,5,4,0,3,8,7,0,0,2] [] [] t53965 = true := by
  dsimp only [t53965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89715_ok]
  decide +kernel
def t53964 : CertTree := (.dual 10001 [(909,p 0xaaa520e4483143188),(455,p 0x55121071e398a),(909,p 0x55121071a318a)] [])
theorem t53964_ok : checkTreeNode 11 72 9 [1,5,4,8,3,0,7,0,0,2] [] [] t53964 = true := by
  decide +kernel
def t53963 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t53963_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,7,0,0,2] [8] [] t53963 = true := by
  decide +kernel
def t53851 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t53851_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,8,5,4,2] [] [] t53851 = true := by
  decide +kernel
def t53850 : CertTree := (.conflictDup 3 5 7 10)
theorem t53850_ok : checkTreeNode 11 72 9 [1,0,0,3,8,7,0,5,4,2] [] [] t53850 = true := by
  decide +kernel
def t53849 : CertTree := (.conflictDup 2 4 7 10)
theorem t53849_ok : checkTreeNode 11 72 9 [1,0,8,3,0,7,0,5,4,2] [] [] t53849 = true := by
  decide +kernel
def t53848 : CertTree := (.conflictDup 0 2 7 9)
theorem t53848_ok : checkTreeNode 11 72 9 [1,8,0,3,0,7,0,5,4,2] [] [] t53848 = true := by
  decide +kernel
def t53847 : CertTree := (.dual 16 [(2,p 0x2a41cc3c62905922082),(1,p 0x1e39cc34629048a1082)] [])
theorem t53847_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,0,5,4,2] [8] [] t53847 = true := by
  decide +kernel
def t53846 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t53846_ok : checkTreeNode 11 72 9 [1,0,0,3,7,0,8,5,4,2] [] [] t53846 = true := by
  decide +kernel
def t53845 : CertTree := (.advance 7 9 t89571)
theorem t53845_ok : checkTreeNode 11 72 9 [1,0,0,3,7,8,0,5,4,2] [] [] t53845 = true := by
  dsimp only [t53845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89571_ok]
  decide +kernel
def t53844 : CertTree := (.conflictDup 2 4 7 10)
theorem t53844_ok : checkTreeNode 11 72 9 [1,0,8,3,7,0,0,5,4,2] [] [] t53844 = true := by
  decide +kernel
def t53843 : CertTree := (.conflictDup 0 2 7 9)
theorem t53843_ok : checkTreeNode 11 72 9 [1,8,0,3,7,0,0,5,4,2] [] [] t53843 = true := by
  decide +kernel
def t53842 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t53842_ok : checkTreeNode 11 72 9 [1,0,0,3,7,0,0,5,4,2] [8] [] t53842 = true := by
  decide +kernel
def t53841 : CertTree := (.dual 2 [(1,p 0x34b14a40a1082),(1,p 0x318c)] [])
theorem t53841_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,8,5,4,2] [] [] t53841 = true := by
  decide +kernel
def t53840 : CertTree := (.advance 7 9 t89570)
theorem t53840_ok : checkTreeNode 11 72 9 [1,0,7,3,0,8,0,5,4,2] [] [] t53840 = true := by
  dsimp only [t53840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89570_ok]
  decide +kernel
def t53839 : CertTree := (.conflictDup 3 5 7 10)
theorem t53839_ok : checkTreeNode 11 72 9 [1,0,7,3,8,0,0,5,4,2] [] [] t53839 = true := by
  decide +kernel
def t53838 : CertTree := (.conflictDup 0 2 7 9)
theorem t53838_ok : checkTreeNode 11 72 9 [1,8,7,3,0,0,0,5,4,2] [] [] t53838 = true := by
  decide +kernel
def t53837 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t53837_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,0,5,4,2] [8] [] t53837 = true := by
  decide +kernel
def t53836 : CertTree := (.advance 7 9 t89569)
theorem t53836_ok : checkTreeNode 11 72 9 [1,7,0,3,0,0,0,5,4,2] [] [] t53836 = true := by
  dsimp only [t53836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89569_ok]
  decide +kernel
def t53835 : CertTree := (.conflictDup 5 7 7 9)
theorem t53835_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,5,8,4,2] [] [] t53835 = true := by
  decide +kernel
def t53834 : CertTree := (.branch false t89565 [(1,t89566),(2,t89567),(7,t89568)])
theorem t53834_ok : checkTreeNode 11 72 9 [1,0,0,3,8,7,5,0,4,2] [] [] t53834 = true := by
  dsimp only [t53834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89565_ok,t89566_ok,t89567_ok,t89568_ok]
  decide +kernel
def t53833 : CertTree := (.branch false t89561 [(1,t89562),(4,t89563),(7,t89564)])
theorem t53833_ok : checkTreeNode 11 72 9 [1,0,8,3,0,7,5,0,4,2] [] [] t53833 = true := by
  dsimp only [t53833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89561_ok,t89562_ok,t89563_ok,t89564_ok]
  decide +kernel
def t53832 : CertTree := (.advance 0 2 t89560)
theorem t53832_ok : checkTreeNode 11 72 9 [1,8,0,3,0,7,5,0,4,2] [] [] t53832 = true := by
  dsimp only [t53832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89560_ok]
  decide +kernel
def t53831 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t53831_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,5,0,4,2] [8] [] t53831 = true := by
  decide +kernel
def t53830 : CertTree := (.branch false t89556 [(1,t89557),(2,t89558),(5,t89559)])
theorem t53830_ok : checkTreeNode 11 72 9 [1,0,0,3,7,0,5,8,4,2] [] [] t53830 = true := by
  dsimp only [t53830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89556_ok,t89557_ok,t89558_ok,t89559_ok]
  decide +kernel
def t53829 : CertTree := (.branch false t89552 [(1,t89553),(2,t89554),(7,t89555)])
theorem t53829_ok : checkTreeNode 11 72 9 [1,0,0,3,7,8,5,0,4,2] [] [] t53829 = true := by
  dsimp only [t53829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89552_ok,t89553_ok,t89554_ok,t89555_ok]
  decide +kernel
def t53828 : CertTree := (.branch false t89548 [(1,t89549),(5,t89550),(7,t89551)])
theorem t53828_ok : checkTreeNode 11 72 9 [1,0,8,3,7,0,5,0,4,2] [] [] t53828 = true := by
  dsimp only [t53828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89548_ok,t89549_ok,t89550_ok,t89551_ok]
  decide +kernel
def t53827 : CertTree := (.advance 0 2 t89547)
theorem t53827_ok : checkTreeNode 11 72 9 [1,8,0,3,7,0,5,0,4,2] [] [] t53827 = true := by
  dsimp only [t53827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89547_ok]
  decide +kernel
def t53826 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t53826_ok : checkTreeNode 11 72 9 [1,0,0,3,7,0,5,0,4,2] [8] [] t53826 = true := by
  decide +kernel
def t53825 : CertTree := (.branch false t89543 [(1,t89544),(4,t89545),(5,t89546)])
theorem t53825_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,5,8,4,2] [] [] t53825 = true := by
  dsimp only [t53825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89543_ok,t89544_ok,t89545_ok,t89546_ok]
  decide +kernel
def t53824 : CertTree := (.branch false t89539 [(1,t89540),(4,t89541),(7,t89542)])
theorem t53824_ok : checkTreeNode 11 72 9 [1,0,7,3,0,8,5,0,4,2] [] [] t53824 = true := by
  dsimp only [t53824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89539_ok,t89540_ok,t89541_ok,t89542_ok]
  decide +kernel
def t53823 : CertTree := (.branch false t89535 [(1,t89536),(5,t89537),(7,t89538)])
theorem t53823_ok : checkTreeNode 11 72 9 [1,0,7,3,8,0,5,0,4,2] [] [] t53823 = true := by
  dsimp only [t53823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89535_ok,t89536_ok,t89537_ok,t89538_ok]
  decide +kernel
def t53822 : CertTree := (.advance 0 2 t89534)
theorem t53822_ok : checkTreeNode 11 72 9 [1,8,7,3,0,0,5,0,4,2] [] [] t53822 = true := by
  dsimp only [t53822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89534_ok]
  decide +kernel
def t53821 : CertTree := (.dual 10000 [(385,p 0x54a41c99e39481ca3162882),(1153,p 0x54941c89a314814a3122082),(385,p 0x318c)] [])
theorem t53821_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,5,0,4,2] [8] [] t53821 = true := by
  decide +kernel
def t53820 : CertTree := (.branch false t89529 [(2,t89530),(4,t89531),(5,t89532),(7,t89533)])
theorem t53820_ok : checkTreeNode 11 72 9 [1,7,0,3,0,0,5,0,4,2] [] [] t53820 = true := by
  dsimp only [t53820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89529_ok,t89530_ok,t89531_ok,t89532_ok,t89533_ok]
  decide +kernel
def t27703 : CertTree := (.conflictDup 1 3 8 10)
theorem t27703_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,0,7,2] [] [] t27703 = true := by
  decide +kernel
def t27702 : CertTree := (.branch false t53968 [(3,t53969),(5,t53970),(6,t53971),(8,t53972)])
theorem t27702_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,7,0,2] [] [] t27702 = true := by
  dsimp only [t27702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53968_ok,t53969_ok,t53970_ok,t53971_ok,t53972_ok]
  decide +kernel
def t27701 : CertTree := (.branch false t53963 [(3,t53964),(5,t53965),(7,t53966),(8,t53967)])
theorem t27701_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,7,0,0,2] [] [] t27701 = true := by
  dsimp only [t27701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53963_ok,t53964_ok,t53965_ok,t53966_ok,t53967_ok]
  decide +kernel
def t27700 : CertTree := (.conflictDup 0 3 4 6)
theorem t27700_ok : checkTreeNode 11 72 8 [1,5,4,0,3,7,0,0,0,2] [] [] t27700 = true := by
  decide +kernel
def t27699 : CertTree := (.conflictDup 0 3 3 5)
theorem t27699_ok : checkTreeNode 11 72 8 [1,5,4,7,3,0,0,0,0,2] [] [] t27699 = true := by
  decide +kernel
def t27698 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t27698_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,0,0,2] [7] [] t27698 = true := by
  decide +kernel
def t27654 : CertTree := (.dual 10000 [(833,p 0x1134629048a1082),(1667,p 0xf2c529048a1082),(833,p 0xd2c529048a1082),(1667,p 0x34529448a1082)] [])
theorem t27654_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,7,5,4,2] [] [] t27654 = true := by
  decide +kernel
def t27653 : CertTree := (.branch false t53847 [(1,t53848),(2,t53849),(4,t53850),(6,t53851)])
theorem t27653_ok : checkTreeNode 11 72 8 [1,0,0,3,0,7,0,5,4,2] [] [] t27653 = true := by
  dsimp only [t27653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53847_ok,t53848_ok,t53849_ok,t53850_ok,t53851_ok]
  decide +kernel
def t27652 : CertTree := (.branch false t53842 [(1,t53843),(2,t53844),(5,t53845),(6,t53846)])
theorem t27652_ok : checkTreeNode 11 72 8 [1,0,0,3,7,0,0,5,4,2] [] [] t27652 = true := by
  dsimp only [t27652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53842_ok,t53843_ok,t53844_ok,t53845_ok,t53846_ok]
  decide +kernel
def t27651 : CertTree := (.branch false t53837 [(1,t53838),(4,t53839),(5,t53840),(6,t53841)])
theorem t27651_ok : checkTreeNode 11 72 8 [1,0,7,3,0,0,0,5,4,2] [] [] t27651 = true := by
  dsimp only [t27651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53837_ok,t53838_ok,t53839_ok,t53840_ok,t53841_ok]
  decide +kernel
def t27650 : CertTree := (.advance 0 2 t53836)
theorem t27650_ok : checkTreeNode 11 72 8 [1,7,0,3,0,0,0,5,4,2] [] [] t27650 = true := by
  dsimp only [t27650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53836_ok]
  decide +kernel
def t27649 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t27649_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,0,5,4,2] [7] [] t27649 = true := by
  decide +kernel
def t27648 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t27648_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,5,7,4,2] [] [] t27648 = true := by
  decide +kernel
def t27647 : CertTree := (.branch false t53831 [(1,t53832),(2,t53833),(4,t53834),(7,t53835)])
theorem t27647_ok : checkTreeNode 11 72 8 [1,0,0,3,0,7,5,0,4,2] [] [] t27647 = true := by
  dsimp only [t27647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53831_ok,t53832_ok,t53833_ok,t53834_ok,t53835_ok]
  decide +kernel
def t27646 : CertTree := (.branch false t53826 [(1,t53827),(2,t53828),(5,t53829),(7,t53830)])
theorem t27646_ok : checkTreeNode 11 72 8 [1,0,0,3,7,0,5,0,4,2] [] [] t27646 = true := by
  dsimp only [t27646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53826_ok,t53827_ok,t53828_ok,t53829_ok,t53830_ok]
  decide +kernel
def t27645 : CertTree := (.branch false t53821 [(1,t53822),(4,t53823),(5,t53824),(7,t53825)])
theorem t27645_ok : checkTreeNode 11 72 8 [1,0,7,3,0,0,5,0,4,2] [] [] t27645 = true := by
  dsimp only [t27645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53821_ok,t53822_ok,t53823_ok,t53824_ok,t53825_ok]
  decide +kernel
def t27644 : CertTree := (.advance 0 2 t53820)
theorem t27644_ok : checkTreeNode 11 72 8 [1,7,0,3,0,0,5,0,4,2] [] [] t27644 = true := by
  dsimp only [t27644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53820_ok]
  decide +kernel
def t27643 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t27643_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,5,0,4,2] [7] [] t27643 = true := by
  decide +kernel
def t11429 : CertTree := (.branch false t27698 [(3,t27699),(5,t27700),(6,t27701),(7,t27702),(8,t27703)])
theorem t11429_ok : checkTreeNode 11 72 7 [1,5,4,0,3,0,0,0,0,2] [] [] t11429 = true := by
  dsimp only [t11429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27698_ok,t27699_ok,t27700_ok,t27701_ok,t27702_ok,t27703_ok]
  decide +kernel
def t11421 : CertTree := (.branch false t27649 [(1,t27650),(2,t27651),(4,t27652),(5,t27653),(6,t27654)])
theorem t11421_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,0,5,4,2] [] [] t11421 = true := by
  dsimp only [t11421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27649_ok,t27650_ok,t27651_ok,t27652_ok,t27653_ok,t27654_ok]
  decide +kernel
def t11420 : CertTree := (.branch false t27643 [(1,t27644),(2,t27645),(4,t27646),(5,t27647),(7,t27648)])
theorem t11420_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,5,0,4,2] [] [] t11420 = true := by
  dsimp only [t11420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27643_ok,t27644_ok,t27645_ok,t27646_ok,t27647_ok,t27648_ok]
  decide +kernel
def t3626 : CertTree := (.advance 0 2 t11429)
theorem t3626_ok : checkTreeNode 11 72 6 [1,5,4,0,3,0,0,0,0,2] [] [] t3626 = true := by
  dsimp only [t3626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11429_ok]
  decide +kernel
def t3625 : CertTree := (.dual 10001 [(147,p 0x2aaaa990628d1883162882),(74,p 0x2aaaa88e628d1883162882),(147,p 0x2aaaa88e628d1883122082),(220,p 0x2aaaa88e628d1483122082),(221,p 0x2aaa278e628d1483122082),(1176,p 0x2aaa278e628b10830e1882)] [])
theorem t3625_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,0,0,2] [5] [] t3625 = true := by
  decide +kernel
def t3623 : CertTree := (.advance 8 10 t11421)
theorem t3623_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,5,4,2] [] [] t3623 = true := by
  dsimp only [t3623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11421_ok]
  decide +kernel
def t3622 : CertTree := (.advance 8 10 t11420)
theorem t3622_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,5,0,4,2] [] [] t3622 = true := by
  dsimp only [t3622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11420_ok]
  decide +kernel
end Pure11L72
