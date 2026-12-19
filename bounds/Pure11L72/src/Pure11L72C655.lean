import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226022 : CertTree := (.conflictDup 0 5 5 8)
theorem t226022_ok : checkTreeNode 11 72 16 [1,4,15,2,8,12,11,7,6,3] [14] [] t226022 = true := by
  decide +kernel
def t226021 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226021_ok : checkTreeNode 11 72 16 [1,4,0,2,8,12,11,7,6,3] [15,14] [] t226021 = true := by
  decide +kernel
def t220701 : CertTree := (.conflictDup 2 4 7 10)
theorem t220701_ok : checkTreeNode 11 72 15 [1,4,14,2,8,12,11,7,6,3] [] [] t220701 = true := by
  decide +kernel
def t220700 : CertTree := (.branch false t226021 [(2,t226022)])
theorem t220700_ok : checkTreeNode 11 72 15 [1,4,0,2,8,12,11,7,6,3] [14] [] t220700 = true := by
  dsimp only [t220700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226021_ok,t226022_ok]
  decide +kernel
def t220699 : CertTree := (.conflictDup 4 6 7 9)
theorem t220699_ok : checkTreeNode 11 72 15 [1,4,11,2,8,12,7,14,6,3] [] [] t220699 = true := by
  decide +kernel
def t220698 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t220698_ok : checkTreeNode 11 72 15 [1,4,11,2,8,12,7,0,6,3] [14] [] t220698 = true := by
  decide +kernel
def t208569 : CertTree := (.branch false t220700 [(2,t220701)])
theorem t208569_ok : checkTreeNode 11 72 14 [1,4,0,2,8,12,11,7,6,3] [] [] t208569 = true := by
  dsimp only [t208569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220700_ok,t220701_ok]
  decide +kernel
def t208568 : CertTree := (.branch false t220698 [(7,t220699)])
theorem t208568_ok : checkTreeNode 11 72 14 [1,4,11,2,8,12,7,0,6,3] [] [] t208568 = true := by
  dsimp only [t208568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220698_ok,t220699_ok]
  decide +kernel
def t208567 : CertTree := (.conflictDup 3 6 7 9)
theorem t208567_ok : checkTreeNode 11 72 14 [1,4,0,2,10,7,8,13,6,3] [11] [] t208567 = true := by
  decide +kernel
def t208566 : CertTree := (.conflictDup 2 4 5 7)
theorem t208566_ok : checkTreeNode 11 72 14 [1,4,13,2,10,7,8,0,6,3] [11] [] t208566 = true := by
  decide +kernel
def t208565 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208565_ok : checkTreeNode 11 72 14 [1,4,0,2,10,7,8,0,6,3] [13,11] [] t208565 = true := by
  decide +kernel
def t185956 : CertTree := (.conflictDup 4 6 7 9)
theorem t185956_ok : checkTreeNode 11 72 13 [1,3,0,8,2,12,6,5,9,7] [] [] t185956 = true := by
  decide +kernel
def t185955 : CertTree := (.conflictDup 0 3 8 10)
theorem t185955_ok : checkTreeNode 11 72 13 [1,3,12,8,2,0,6,5,9,7] [] [] t185955 = true := by
  decide +kernel
def t185954 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185954_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,6,5,9,7] [12] [] t185954 = true := by
  decide +kernel
def t185637 : CertTree := (.advance 7 9 t208569)
theorem t185637_ok : checkTreeNode 11 72 13 [1,4,0,2,8,12,11,7,6,3] [] [] t185637 = true := by
  dsimp only [t185637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208569_ok]
  decide +kernel
def t185636 : CertTree := (.conflictDup 1 3 7 10)
theorem t185636_ok : checkTreeNode 11 72 13 [1,4,12,2,8,0,11,7,6,3] [] [] t185636 = true := by
  decide +kernel
def t185635 : CertTree := (.dual 8 [(1,p 0x44631431882c518820c2)] [])
theorem t185635_ok : checkTreeNode 11 72 13 [1,4,0,2,8,0,11,7,6,3] [12] [] t185635 = true := by
  decide +kernel
def t185634 : CertTree := (.conflictDup 4 6 6 8)
theorem t185634_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,12,7,6,3] [] [] t185634 = true := by
  decide +kernel
def t185633 : CertTree := (.conflictDup 1 3 7 10)
theorem t185633_ok : checkTreeNode 11 72 13 [1,4,12,2,8,11,0,7,6,3] [] [] t185633 = true := by
  decide +kernel
def t185632 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185632_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,0,7,6,3] [12] [] t185632 = true := by
  decide +kernel
def t185631 : CertTree := (.conflictDup 4 6 7 10)
theorem t185631_ok : checkTreeNode 11 72 13 [1,4,0,2,8,12,7,11,6,3] [] [] t185631 = true := by
  decide +kernel
def t185630 : CertTree := (.conflictDup 0 3 7 9)
theorem t185630_ok : checkTreeNode 11 72 13 [1,4,12,2,8,0,7,11,6,3] [] [] t185630 = true := by
  decide +kernel
def t185629 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t185629_ok : checkTreeNode 11 72 13 [1,4,0,2,8,0,7,11,6,3] [12] [] t185629 = true := by
  decide +kernel
def t185628 : CertTree := (.conflictDup 3 6 7 10)
theorem t185628_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,7,12,6,3] [] [] t185628 = true := by
  decide +kernel
def t185627 : CertTree := (.conflictDup 1 4 5 7)
theorem t185627_ok : checkTreeNode 11 72 13 [1,4,12,2,8,11,7,0,6,3] [] [] t185627 = true := by
  decide +kernel
def t185626 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t185626_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,7,0,6,3] [12] [] t185626 = true := by
  decide +kernel
def t185625 : CertTree := (.conflictDup 2 5 7 10)
theorem t185625_ok : checkTreeNode 11 72 13 [1,4,11,2,8,0,7,12,6,3] [] [] t185625 = true := by
  decide +kernel
def t185624 : CertTree := (.advance 2 4 t208568)
theorem t185624_ok : checkTreeNode 11 72 13 [1,4,11,2,8,12,7,0,6,3] [] [] t185624 = true := by
  dsimp only [t185624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208568_ok]
  decide +kernel
def t185623 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185623_ok : checkTreeNode 11 72 13 [1,4,11,2,8,0,7,0,6,3] [12] [] t185623 = true := by
  decide +kernel
def t185622 : CertTree := (.conflictDup 3 6 6 8)
theorem t185622_ok : checkTreeNode 11 72 13 [1,4,0,2,11,7,12,8,6,3] [10] [] t185622 = true := by
  decide +kernel
def t185621 : CertTree := (.conflictDup 0 3 7 10)
theorem t185621_ok : checkTreeNode 11 72 13 [1,4,12,2,11,7,0,8,6,3] [10] [] t185621 = true := by
  decide +kernel
def t185620 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185620_ok : checkTreeNode 11 72 13 [1,4,0,2,11,7,0,8,6,3] [12,10] [] t185620 = true := by
  decide +kernel
def t185619 : CertTree := (.branch false t208565 [(2,t208566),(7,t208567)])
theorem t185619_ok : checkTreeNode 11 72 13 [1,4,0,2,10,7,8,0,6,3] [11] [] t185619 = true := by
  dsimp only [t185619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208565_ok,t208566_ok,t208567_ok]
  decide +kernel
def t185618 : CertTree := (.conflictDup 5 7 7 9)
theorem t185618_ok : checkTreeNode 11 72 13 [1,4,0,2,8,7,11,12,6,3] [] [] t185618 = true := by
  decide +kernel
def t185617 : CertTree := (.conflictDup 1 4 5 7)
theorem t185617_ok : checkTreeNode 11 72 13 [1,4,12,2,8,7,11,0,6,3] [] [] t185617 = true := by
  decide +kernel
def t185616 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t185616_ok : checkTreeNode 11 72 13 [1,4,0,2,8,7,11,0,6,3] [12] [] t185616 = true := by
  decide +kernel
def t154479 : CertTree := (.branch false t185954 [(2,t185955),(5,t185956)])
theorem t154479_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,6,5,9,7] [] [] t154479 = true := by
  dsimp only [t154479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185954_ok,t185955_ok,t185956_ok]
  decide +kernel
def t154478 : CertTree := (.conflictDup 6 8 8 10)
theorem t154478_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,11,5,9,7] [] [] t154478 = true := by
  decide +kernel
def t154477 : CertTree := (.conflictDup 2 4 7 10)
theorem t154477_ok : checkTreeNode 11 72 12 [1,3,11,10,2,6,0,5,9,7] [] [] t154477 = true := by
  decide +kernel
def t154476 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t154476_ok : checkTreeNode 11 72 12 [1,3,0,10,2,6,0,5,9,7] [11] [] t154476 = true := by
  decide +kernel
def t154475 : CertTree := (.conflictDup 5 7 8 10)
theorem t154475_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,11,5,10,7] [] [] t154475 = true := by
  decide +kernel
def t154474 : CertTree := (.conflictDup 2 5 7 10)
theorem t154474_ok : checkTreeNode 11 72 12 [1,3,9,11,2,6,0,5,10,7] [] [] t154474 = true := by
  decide +kernel
def t154473 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154473_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,0,5,10,7] [11] [] t154473 = true := by
  decide +kernel
def t154472 : CertTree := (.conflictDup 4 7 8 10)
theorem t154472_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,10,5,11,7] [] [] t154472 = true := by
  decide +kernel
def t154471 : CertTree := (.conflictDup 1 4 4 8)
theorem t154471_ok : checkTreeNode 11 72 12 [1,3,9,11,2,6,10,5,0,7] [] [] t154471 = true := by
  decide +kernel
def t154470 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t154470_ok : checkTreeNode 11 72 12 [1,3,9,0,2,6,10,5,0,7] [11] [] t154470 = true := by
  decide +kernel
def t154469 : CertTree := (.conflictDup 6 8 8 10)
theorem t154469_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,11,5,7,9] [] [] t154469 = true := by
  decide +kernel
def t154468 : CertTree := (.conflictDup 2 4 7 10)
theorem t154468_ok : checkTreeNode 11 72 12 [1,3,10,11,2,6,0,5,7,9] [] [] t154468 = true := by
  decide +kernel
def t154467 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154467_ok : checkTreeNode 11 72 12 [1,3,10,0,2,6,0,5,7,9] [11] [] t154467 = true := by
  decide +kernel
def t154466 : CertTree := (.conflictDup 5 7 7 10)
theorem t154466_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,10,5,9,7] [] [] t154466 = true := by
  decide +kernel
def t154465 : CertTree := (.conflictDup 0 4 7 10)
theorem t154465_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,10,5,9,7] [] [] t154465 = true := by
  decide +kernel
def t154464 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154464_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,10,5,9,7] [11] [] t154464 = true := by
  decide +kernel
def t154463 : CertTree := (.conflictDup 6 8 8 10)
theorem t154463_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,11,5,9,7] [] [] t154463 = true := by
  decide +kernel
def t154462 : CertTree := (.conflictDup 0 4 7 10)
theorem t154462_ok : checkTreeNode 11 72 12 [1,3,11,6,2,10,0,5,9,7] [] [] t154462 = true := by
  decide +kernel
def t154461 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t154461_ok : checkTreeNode 11 72 12 [1,3,0,6,2,10,0,5,9,7] [11] [] t154461 = true := by
  decide +kernel
def t153968 : CertTree := (.conflictDup 3 5 7 9)
theorem t153968_ok : checkTreeNode 11 72 12 [1,4,0,2,11,10,8,7,6,3] [] [] t153968 = true := by
  decide +kernel
def t153967 : CertTree := (.conflictDup 0 3 7 10)
theorem t153967_ok : checkTreeNode 11 72 12 [1,4,11,2,0,10,8,7,6,3] [] [] t153967 = true := by
  decide +kernel
def t153966 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t153966_ok : checkTreeNode 11 72 12 [1,4,0,2,0,10,8,7,6,3] [11] [] t153966 = true := by
  decide +kernel
def t153965 : CertTree := (.conflictDup 4 6 6 9)
theorem t153965_ok : checkTreeNode 11 72 12 [1,4,0,2,10,11,8,7,6,3] [] [] t153965 = true := by
  decide +kernel
def t153964 : CertTree := (.conflictDup 0 3 7 10)
theorem t153964_ok : checkTreeNode 11 72 12 [1,4,11,2,10,0,8,7,6,3] [] [] t153964 = true := by
  decide +kernel
def t153963 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t153963_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,8,7,6,3] [11] [] t153963 = true := by
  decide +kernel
def t153962 : CertTree := (.conflictDup 3 5 7 9)
theorem t153962_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,10,7,6,3] [] [] t153962 = true := by
  decide +kernel
def t153961 : CertTree := (.conflictDup 0 3 7 10)
theorem t153961_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,10,7,6,3] [] [] t153961 = true := by
  decide +kernel
def t153960 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t153960_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,10,7,6,3] [11] [] t153960 = true := by
  decide +kernel
def t153959 : CertTree := (.conflictDup 4 6 6 8)
theorem t153959_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,11,7,6,3] [] [] t153959 = true := by
  decide +kernel
def t153958 : CertTree := (.conflictDup 0 3 7 10)
theorem t153958_ok : checkTreeNode 11 72 12 [1,4,11,2,10,8,0,7,6,3] [] [] t153958 = true := by
  decide +kernel
def t153957 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t153957_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,0,7,6,3] [11] [] t153957 = true := by
  decide +kernel
def t153956 : CertTree := (.branch false t185635 [(2,t185636),(5,t185637)])
theorem t153956_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,11,7,6,3] [] [] t153956 = true := by
  dsimp only [t153956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185635_ok,t185636_ok,t185637_ok]
  decide +kernel
def t153955 : CertTree := (.branch false t185632 [(2,t185633),(6,t185634)])
theorem t153955_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,0,7,6,3] [] [] t153955 = true := by
  dsimp only [t153955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185632_ok,t185633_ok,t185634_ok]
  decide +kernel
def t153954 : CertTree := (.conflictDup 0 3 7 10)
theorem t153954_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,0,7,6,3] [] [] t153954 = true := by
  decide +kernel
def t153953 : CertTree := (.dual 4 [(1,p 0xf18c61220c4),(3,p 0x1e318c)] [])
theorem t153953_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,0,7,6,3] [11] [] t153953 = true := by
  decide +kernel
def t153952 : CertTree := (.conflictDup 4 6 6 9)
theorem t153952_ok : checkTreeNode 11 72 12 [1,4,0,2,10,11,7,8,6,3] [] [] t153952 = true := by
  decide +kernel
def t153951 : CertTree := (.conflictDup 1 4 7 10)
theorem t153951_ok : checkTreeNode 11 72 12 [1,4,11,2,10,0,7,8,6,3] [] [] t153951 = true := by
  decide +kernel
def t153950 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t153950_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,7,8,6,3] [11] [] t153950 = true := by
  decide +kernel
def t153949 : CertTree := (.conflictDup 4 6 7 10)
theorem t153949_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,7,10,6,3] [] [] t153949 = true := by
  decide +kernel
def t153948 : CertTree := (.conflictDup 0 3 7 9)
theorem t153948_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,7,10,6,3] [] [] t153948 = true := by
  decide +kernel
def t153947 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t153947_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,7,10,6,3] [11] [] t153947 = true := by
  decide +kernel
def t153946 : CertTree := (.conflictDup 3 6 7 10)
theorem t153946_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,7,11,6,3] [] [] t153946 = true := by
  decide +kernel
def t153945 : CertTree := (.conflictDup 1 3 5 7)
theorem t153945_ok : checkTreeNode 11 72 12 [1,4,11,2,10,8,7,0,6,3] [] [] t153945 = true := by
  decide +kernel
def t153944 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t153944_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,7,0,6,3] [11] [] t153944 = true := by
  decide +kernel
def t153943 : CertTree := (.branch false t185629 [(2,t185630),(5,t185631)])
theorem t153943_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,7,11,6,3] [] [] t153943 = true := by
  dsimp only [t153943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185629_ok,t185630_ok,t185631_ok]
  decide +kernel
def t153942 : CertTree := (.branch false t185626 [(2,t185627),(7,t185628)])
theorem t153942_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,7,0,6,3] [] [] t153942 = true := by
  dsimp only [t153942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185626_ok,t185627_ok,t185628_ok]
  decide +kernel
def t153941 : CertTree := (.branch false t185623 [(5,t185624),(7,t185625)])
theorem t153941_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,7,0,6,3] [] [] t153941 = true := by
  dsimp only [t153941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185623_ok,t185624_ok,t185625_ok]
  decide +kernel
def t153940 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t153940_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,7,0,6,3] [11] [] t153940 = true := by
  decide +kernel
def t153939 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t153939_ok : checkTreeNode 11 72 12 [1,4,0,2,0,7,11,8,6,3] [10] [] t153939 = true := by
  decide +kernel
def t153938 : CertTree := (.branch false t185620 [(2,t185621),(6,t185622)])
theorem t153938_ok : checkTreeNode 11 72 12 [1,4,0,2,11,7,0,8,6,3] [10] [] t153938 = true := by
  dsimp only [t153938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185620_ok,t185621_ok,t185622_ok]
  decide +kernel
def t153937 : CertTree := (.conflictDup 1 4 7 10)
theorem t153937_ok : checkTreeNode 11 72 12 [1,4,11,2,0,7,0,8,6,3] [10] [] t153937 = true := by
  decide +kernel
def t153936 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153936_ok : checkTreeNode 11 72 12 [1,4,0,2,0,7,0,8,6,3] [11,10] [] t153936 = true := by
  decide +kernel
def t153935 : CertTree := (.conflictDup 4 6 6 8)
theorem t153935_ok : checkTreeNode 11 72 12 [1,4,0,2,11,7,8,10,6,3] [] [] t153935 = true := by
  decide +kernel
def t153934 : CertTree := (.conflictDup 0 3 7 9)
theorem t153934_ok : checkTreeNode 11 72 12 [1,4,11,2,0,7,8,10,6,3] [] [] t153934 = true := by
  decide +kernel
def t153933 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t153933_ok : checkTreeNode 11 72 12 [1,4,0,2,0,7,8,10,6,3] [11] [] t153933 = true := by
  decide +kernel
def t153932 : CertTree := (.conflictDup 4 6 7 9)
theorem t153932_ok : checkTreeNode 11 72 12 [1,4,0,2,10,7,8,11,6,3] [] [] t153932 = true := by
  decide +kernel
def t153931 : CertTree := (.conflictDup 1 3 5 7)
theorem t153931_ok : checkTreeNode 11 72 12 [1,4,11,2,10,7,8,0,6,3] [] [] t153931 = true := by
  decide +kernel
def t153930 : CertTree := (.advance 3 5 t185619)
theorem t153930_ok : checkTreeNode 11 72 12 [1,4,0,2,10,7,8,0,6,3] [11] [] t153930 = true := by
  dsimp only [t153930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185619_ok]
  decide +kernel
def t153929 : CertTree := (.conflictDup 3 6 7 9)
theorem t153929_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,0,11,6,3] [] [] t153929 = true := by
  decide +kernel
def t153928 : CertTree := (.branch false t185616 [(2,t185617),(7,t185618)])
theorem t153928_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,11,0,6,3] [] [] t153928 = true := by
  dsimp only [t153928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185616_ok,t185617_ok,t185618_ok]
  decide +kernel
def t153927 : CertTree := (.conflictDup 1 3 4 6)
theorem t153927_ok : checkTreeNode 11 72 12 [1,4,11,2,8,7,0,0,6,3] [] [] t153927 = true := by
  decide +kernel
def t153926 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t153926_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,0,0,6,3] [11] [] t153926 = true := by
  decide +kernel
def t116813 : CertTree := (.advance 6 8 t154479)
theorem t116813_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,6,5,9,7] [] [] t116813 = true := by
  dsimp only [t116813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154479_ok]
  decide +kernel
def t116812 : CertTree := (.conflictDup 5 7 8 10)
theorem t116812_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,10,5,9,7] [] [] t116812 = true := by
  decide +kernel
def t116811 : CertTree := (.branch false t154476 [(2,t154477),(6,t154478)])
theorem t116811_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,0,5,9,7] [] [] t116811 = true := by
  dsimp only [t116811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154476_ok,t154477_ok,t154478_ok]
  decide +kernel
def t116810 : CertTree := (.conflictDup 0 3 7 9)
theorem t116810_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,0,5,9,7] [] [] t116810 = true := by
  decide +kernel
def t116809 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116809_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,0,5,9,7] [10] [] t116809 = true := by
  decide +kernel
def t116808 : CertTree := (.branch false t154473 [(3,t154474),(6,t154475)])
theorem t116808_ok : checkTreeNode 11 72 11 [1,3,9,0,2,6,0,5,10,7] [] [] t116808 = true := by
  dsimp only [t116808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154473_ok,t154474_ok,t154475_ok]
  decide +kernel
def t116807 : CertTree := (.branch false t154470 [(3,t154471),(8,t154472)])
theorem t116807_ok : checkTreeNode 11 72 11 [1,3,9,0,2,6,10,5,0,7] [] [] t116807 = true := by
  dsimp only [t116807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154470_ok,t154471_ok,t154472_ok]
  decide +kernel
def t116806 : CertTree := (.conflictDup 1 3 3 5)
theorem t116806_ok : checkTreeNode 11 72 11 [1,3,9,10,2,6,0,5,0,7] [] [] t116806 = true := by
  decide +kernel
def t116805 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t116805_ok : checkTreeNode 11 72 11 [1,3,9,0,2,6,0,5,0,7] [10] [] t116805 = true := by
  decide +kernel
def t116804 : CertTree := (.conflictDup 5 7 8 10)
theorem t116804_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,10,5,7,9] [] [] t116804 = true := by
  decide +kernel
def t116803 : CertTree := (.conflictDup 3 5 7 9)
theorem t116803_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,0,5,7,9] [] [] t116803 = true := by
  decide +kernel
def t116802 : CertTree := (.branch false t154467 [(3,t154468),(6,t154469)])
theorem t116802_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,0,5,7,9] [] [] t116802 = true := by
  dsimp only [t116802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154467_ok,t154468_ok,t154469_ok]
  decide +kernel
def t116801 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116801_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,0,5,7,9] [10] [] t116801 = true := by
  decide +kernel
def t116800 : CertTree := (.branch false t154464 [(2,t154465),(5,t154466)])
theorem t116800_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,10,5,9,7] [] [] t116800 = true := by
  dsimp only [t116800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154464_ok,t154465_ok,t154466_ok]
  decide +kernel
def t116799 : CertTree := (.branch false t154461 [(2,t154462),(6,t154463)])
theorem t116799_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,0,5,9,7] [] [] t116799 = true := by
  dsimp only [t116799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154461_ok,t154462_ok,t154463_ok]
  decide +kernel
def t116798 : CertTree := (.conflictDup 2 4 8 10)
theorem t116798_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,0,5,9,7] [] [] t116798 = true := by
  decide +kernel
def t116797 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116797_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,0,5,9,7] [10] [] t116797 = true := by
  decide +kernel
def t116224 : CertTree := (.branch false t153966 [(2,t153967),(4,t153968)])
theorem t116224_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,8,7,6,3] [] [] t116224 = true := by
  dsimp only [t116224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153966_ok,t153967_ok,t153968_ok]
  decide +kernel
def t116223 : CertTree := (.branch false t153963 [(2,t153964),(5,t153965)])
theorem t116223_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,8,7,6,3] [] [] t116223 = true := by
  dsimp only [t116223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153963_ok,t153964_ok,t153965_ok]
  decide +kernel
def t116222 : CertTree := (.conflictDup 1 4 7 10)
theorem t116222_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,8,7,6,3] [] [] t116222 = true := by
  decide +kernel
def t116221 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t116221_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,8,7,6,3] [10] [] t116221 = true := by
  decide +kernel
def t116220 : CertTree := (.branch false t153960 [(2,t153961),(4,t153962)])
theorem t116220_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,10,7,6,3] [] [] t116220 = true := by
  dsimp only [t116220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153960_ok,t153961_ok,t153962_ok]
  decide +kernel
def t116219 : CertTree := (.branch false t153957 [(2,t153958),(6,t153959)])
theorem t116219_ok : checkTreeNode 11 72 11 [1,4,0,2,10,8,0,7,6,3] [] [] t116219 = true := by
  dsimp only [t116219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153957_ok,t153958_ok,t153959_ok]
  decide +kernel
def t116218 : CertTree := (.conflictDup 1 4 7 10)
theorem t116218_ok : checkTreeNode 11 72 11 [1,4,10,2,0,8,0,7,6,3] [] [] t116218 = true := by
  decide +kernel
def t116217 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t116217_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,0,7,6,3] [10] [] t116217 = true := by
  decide +kernel
def t116216 : CertTree := (.branch false t153953 [(2,t153954),(5,t153955),(6,t153956)])
theorem t116216_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,0,7,6,3] [] [] t116216 = true := by
  dsimp only [t116216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153953_ok,t153954_ok,t153955_ok,t153956_ok]
  decide +kernel
def t116215 : CertTree := (.conflictDup 5 7 7 10)
theorem t116215_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,7,8,6,3] [] [] t116215 = true := by
  decide +kernel
def t116214 : CertTree := (.branch false t153950 [(2,t153951),(5,t153952)])
theorem t116214_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,7,8,6,3] [] [] t116214 = true := by
  dsimp only [t116214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153950_ok,t153951_ok,t153952_ok]
  decide +kernel
def t116213 : CertTree := (.conflictDup 0 4 7 10)
theorem t116213_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,7,8,6,3] [] [] t116213 = true := by
  decide +kernel
def t116212 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t116212_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,7,8,6,3] [10] [] t116212 = true := by
  decide +kernel
def t116211 : CertTree := (.branch false t153947 [(2,t153948),(4,t153949)])
theorem t116211_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,7,10,6,3] [] [] t116211 = true := by
  dsimp only [t116211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153947_ok,t153948_ok,t153949_ok]
  decide +kernel
def t116210 : CertTree := (.branch false t153944 [(2,t153945),(7,t153946)])
theorem t116210_ok : checkTreeNode 11 72 11 [1,4,0,2,10,8,7,0,6,3] [] [] t116210 = true := by
  dsimp only [t116210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153944_ok,t153945_ok,t153946_ok]
  decide +kernel
def t116209 : CertTree := (.conflictDup 0 3 5 7)
theorem t116209_ok : checkTreeNode 11 72 11 [1,4,10,2,0,8,7,0,6,3] [] [] t116209 = true := by
  decide +kernel
def t116208 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t116208_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,7,0,6,3] [10] [] t116208 = true := by
  decide +kernel
def t116207 : CertTree := (.branch false t153940 [(2,t153941),(5,t153942),(7,t153943)])
theorem t116207_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,7,0,6,3] [] [] t116207 = true := by
  dsimp only [t116207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153940_ok,t153941_ok,t153942_ok,t153943_ok]
  decide +kernel
def t116206 : CertTree := (.conflictDup 5 7 7 10)
theorem t116206_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,10,8,6,3] [] [] t116206 = true := by
  decide +kernel
def t116205 : CertTree := (.conflictDup 4 6 7 10)
theorem t116205_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,0,8,6,3] [] [] t116205 = true := by
  decide +kernel
def t116204 : CertTree := (.conflictDup 0 4 7 10)
theorem t116204_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,0,8,6,3] [] [] t116204 = true := by
  decide +kernel
def t116203 : CertTree := (.branch false t153936 [(2,t153937),(4,t153938),(6,t153939)])
theorem t116203_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,0,8,6,3] [10] [] t116203 = true := by
  dsimp only [t116203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153936_ok,t153937_ok,t153938_ok,t153939_ok]
  decide +kernel
def t116202 : CertTree := (.branch false t153933 [(2,t153934),(4,t153935)])
theorem t116202_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,8,10,6,3] [] [] t116202 = true := by
  dsimp only [t116202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153933_ok,t153934_ok,t153935_ok]
  decide +kernel
def t116201 : CertTree := (.branch false t153930 [(2,t153931),(7,t153932)])
theorem t116201_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,8,0,6,3] [] [] t116201 = true := by
  dsimp only [t116201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153930_ok,t153931_ok,t153932_ok]
  decide +kernel
def t116200 : CertTree := (.conflictDup 0 3 5 7)
theorem t116200_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,8,0,6,3] [] [] t116200 = true := by
  decide +kernel
def t116199 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t116199_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,8,0,6,3] [10] [] t116199 = true := by
  decide +kernel
def t116198 : CertTree := (.branch false t153926 [(2,t153927),(6,t153928),(7,t153929)])
theorem t116198_ok : checkTreeNode 11 72 11 [1,4,0,2,8,7,0,0,6,3] [] [] t116198 = true := by
  dsimp only [t116198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153926_ok,t153927_ok,t153928_ok,t153929_ok]
  decide +kernel
def t78295 : CertTree := (.conflictDup 5 7 8 10)
theorem t78295_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,6,5,8,7] [] [] t78295 = true := by
  decide +kernel
def t78294 : CertTree := (.conflictDup 3 5 6 8)
theorem t78294_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,6,5,8,7] [] [] t78294 = true := by
  decide +kernel
def t78293 : CertTree := (.conflictDup 0 3 7 9)
theorem t78293_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,6,5,8,7] [] [] t78293 = true := by
  decide +kernel
def t78292 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78292_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,6,5,8,7] [9] [] t78292 = true := by
  decide +kernel
def t78291 : CertTree := (.advance 3 5 t116813)
theorem t78291_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,5,9,7] [] [] t78291 = true := by
  dsimp only [t78291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116813_ok]
  decide +kernel
def t78290 : CertTree := (.conflictDup 4 6 6 8)
theorem t78290_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,6,5,0,7] [] [] t78290 = true := by
  decide +kernel
def t78289 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t78289_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,6,5,0,7] [] [] t78289 = true := by
  decide +kernel
def t78288 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78288_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,5,0,7] [9] [] t78288 = true := by
  decide +kernel
def t78287 : CertTree := (.conflictDup 5 7 8 10)
theorem t78287_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,6,5,7,8] [] [] t78287 = true := by
  decide +kernel
def t78286 : CertTree := (.conflictDup 3 5 6 8)
theorem t78286_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,6,5,7,8] [] [] t78286 = true := by
  decide +kernel
def t78285 : CertTree := (.conflictDup 1 3 7 9)
theorem t78285_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,6,5,7,8] [] [] t78285 = true := by
  decide +kernel
def t78284 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78284_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,6,5,7,8] [9] [] t78284 = true := by
  decide +kernel
def t78283 : CertTree := (.branch false t116809 [(2,t116810),(3,t116811),(6,t116812)])
theorem t78283_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,5,9,7] [] [] t78283 = true := by
  dsimp only [t78283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116809_ok,t116810_ok,t116811_ok,t116812_ok]
  decide +kernel
def t78282 : CertTree := (.dual 9999 [(476,p 0x54a4a0524e292614929134618830c2),(476,p 0x15292812938d1c318818c2),(953,p 0xa92940b1c318818c2)] [])
theorem t78282_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,9,5,0,7] [] [] t78282 = true := by
  decide +kernel
def t78281 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t78281_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,0,5,0,7] [] [] t78281 = true := by
  decide +kernel
def t78280 : CertTree := (.branch false t116805 [(3,t116806),(6,t116807),(8,t116808)])
theorem t78280_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,0,5,0,7] [] [] t78280 = true := by
  dsimp only [t78280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116805_ok,t116806_ok,t116807_ok,t116808_ok]
  decide +kernel
def t78279 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t78279_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,5,0,7] [9] [] t78279 = true := by
  decide +kernel
def t78278 : CertTree := (.branch false t116801 [(2,t116802),(3,t116803),(6,t116804)])
theorem t78278_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,5,7,9] [] [] t78278 = true := by
  dsimp only [t78278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116801_ok,t116802_ok,t116803_ok,t116804_ok]
  decide +kernel
def t78277 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t78277_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,9,5,7,0] [] [] t78277 = true := by
  decide +kernel
def t78276 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t78276_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,0,5,7,0] [] [] t78276 = true := by
  decide +kernel
def t78275 : CertTree := (.conflictDup 1 3 7 9)
theorem t78275_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,0,5,7,0] [] [] t78275 = true := by
  decide +kernel
def t78274 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t78274_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,5,7,0] [9] [] t78274 = true := by
  decide +kernel
def t78273 : CertTree := (.branch false t116797 [(2,t116798),(5,t116799),(6,t116800)])
theorem t78273_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,5,9,7] [] [] t78273 = true := by
  dsimp only [t78273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116797_ok,t116798_ok,t116799_ok,t116800_ok]
  decide +kernel
def t78272 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t78272_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,9,5,0,7] [] [] t78272 = true := by
  decide +kernel
def t78271 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t78271_ok : checkTreeNode 11 72 10 [1,3,0,6,2,9,0,5,0,7] [] [] t78271 = true := by
  decide +kernel
def t78270 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t78270_ok : checkTreeNode 11 72 10 [1,3,9,6,2,0,0,5,0,7] [] [] t78270 = true := by
  decide +kernel
def t78269 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t78269_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,5,0,7] [9] [] t78269 = true := by
  decide +kernel
def t77712 : CertTree := (.branch false t116221 [(2,t116222),(4,t116223),(5,t116224)])
theorem t77712_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,8,7,6,3] [] [] t77712 = true := by
  dsimp only [t77712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116221_ok,t116222_ok,t116223_ok,t116224_ok]
  decide +kernel
def t77711 : CertTree := (.branch false t116217 [(2,t116218),(4,t116219),(6,t116220)])
theorem t77711_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,0,7,6,3] [] [] t77711 = true := by
  dsimp only [t77711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116217_ok,t116218_ok,t116219_ok,t116220_ok]
  decide +kernel
def t77710 : CertTree := (.advance 3 5 t116216)
theorem t77710_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,0,7,6,3] [] [] t77710 = true := by
  dsimp only [t77710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116216_ok]
  decide +kernel
def t77709 : CertTree := (.branch false t116212 [(2,t116213),(4,t116214),(5,t116215)])
theorem t77709_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,7,8,6,3] [] [] t77709 = true := by
  dsimp only [t77709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116212_ok,t116213_ok,t116214_ok,t116215_ok]
  decide +kernel
def t77708 : CertTree := (.branch false t116208 [(2,t116209),(4,t116210),(7,t116211)])
theorem t77708_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,7,0,6,3] [] [] t77708 = true := by
  dsimp only [t77708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116208_ok,t116209_ok,t116210_ok,t116211_ok]
  decide +kernel
def t77707 : CertTree := (.advance 3 5 t116207)
theorem t77707_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,7,0,6,3] [] [] t77707 = true := by
  dsimp only [t77707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116207_ok]
  decide +kernel
def t77706 : CertTree := (.branch false t116203 [(2,t116204),(4,t116205),(6,t116206)])
theorem t77706_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,0,8,6,3] [] [] t77706 = true := by
  dsimp only [t77706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116203_ok,t116204_ok,t116205_ok,t116206_ok]
  decide +kernel
def t77705 : CertTree := (.branch false t116199 [(2,t116200),(4,t116201),(7,t116202)])
theorem t77705_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,8,0,6,3] [] [] t77705 = true := by
  dsimp only [t77705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116199_ok,t116200_ok,t116201_ok,t116202_ok]
  decide +kernel
def t77704 : CertTree := (.advance 3 5 t116198)
theorem t77704_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,0,0,6,3] [] [] t77704 = true := by
  dsimp only [t77704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116198_ok]
  decide +kernel
def t44914 : CertTree := (.branch false t78292 [(2,t78293),(3,t78294),(5,t78295)])
theorem t44914_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,5,8,7] [] [] t44914 = true := by
  dsimp only [t44914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78292_ok,t78293_ok,t78294_ok,t78295_ok]
  decide +kernel
def t44913 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t44913_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,6,5,0,7] [] [] t44913 = true := by
  decide +kernel
def t44912 : CertTree := (.branch false t78288 [(2,t78289),(5,t78290),(8,t78291)])
theorem t44912_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,6,5,0,7] [] [] t44912 = true := by
  dsimp only [t44912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78288_ok,t78289_ok,t78290_ok,t78291_ok]
  decide +kernel
def t44911 : CertTree := (.conflictDup 1 3 6 8)
theorem t44911_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,6,5,0,7] [] [] t44911 = true := by
  decide +kernel
def t44910 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t44910_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,5,0,7] [8] [] t44910 = true := by
  decide +kernel
def t44909 : CertTree := (.branch false t78284 [(2,t78285),(3,t78286),(5,t78287)])
theorem t44909_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,5,7,8] [] [] t44909 = true := by
  dsimp only [t44909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78284_ok,t78285_ok,t78286_ok,t78287_ok]
  decide +kernel
def t44908 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t44908_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,6,5,7,0] [] [] t44908 = true := by
  decide +kernel
def t44907 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44907_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,6,5,7,0] [] [] t44907 = true := by
  decide +kernel
def t44906 : CertTree := (.conflictDup 0 3 7 9)
theorem t44906_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,6,5,7,0] [] [] t44906 = true := by
  decide +kernel
def t44905 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44905_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,5,7,0] [8] [] t44905 = true := by
  decide +kernel
def t44904 : CertTree := (.branch false t78279 [(2,t78280),(3,t78281),(6,t78282),(8,t78283)])
theorem t44904_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,0,5,0,7] [] [] t44904 = true := by
  dsimp only [t44904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78279_ok,t78280_ok,t78281_ok,t78282_ok,t78283_ok]
  decide +kernel
def t44903 : CertTree := (.branch false t78274 [(2,t78275),(3,t78276),(6,t78277),(9,t78278)])
theorem t44903_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,0,5,7,0] [] [] t44903 = true := by
  dsimp only [t44903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78274_ok,t78275_ok,t78276_ok,t78277_ok,t78278_ok]
  decide +kernel
def t44902 : CertTree := (.branch false t78269 [(2,t78270),(5,t78271),(6,t78272),(8,t78273)])
theorem t44902_ok : checkTreeNode 11 72 9 [1,3,0,6,2,0,0,5,0,7] [] [] t44902 = true := by
  dsimp only [t44902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78269_ok,t78270_ok,t78271_ok,t78272_ok,t78273_ok]
  decide +kernel
def t44901 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t44901_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,5,8,7] [] [] t44901 = true := by
  decide +kernel
def t44900 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x25291a318a),(2,p 0x4a52)] [])
theorem t44900_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,8,5,0,7] [] [] t44900 = true := by
  decide +kernel
def t44899 : CertTree := (.conflictDup 0 3 4 6)
theorem t44899_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,0,5,0,7] [] [] t44899 = true := by
  decide +kernel
def t44898 : CertTree := (.conflictDup 0 3 3 5)
theorem t44898_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,0,5,0,7] [] [] t44898 = true := by
  decide +kernel
def t44897 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t44897_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,5,0,7] [8] [] t44897 = true := by
  decide +kernel
def t44490 : CertTree := (.advance 8 10 t77712)
theorem t44490_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,8,7,6,3] [] [] t44490 = true := by
  dsimp only [t44490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77712_ok]
  decide +kernel
def t44489 : CertTree := (.advance 8 10 t77711)
theorem t44489_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,0,7,6,3] [] [] t44489 = true := by
  dsimp only [t44489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77711_ok]
  decide +kernel
def t44488 : CertTree := (.advance 8 10 t77710)
theorem t44488_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,0,7,6,3] [] [] t44488 = true := by
  dsimp only [t44488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77710_ok]
  decide +kernel
def t44487 : CertTree := (.conflictDup 0 3 7 9)
theorem t44487_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,0,7,6,3] [] [] t44487 = true := by
  decide +kernel
def t44486 : CertTree := (.dual 9998 [(769,p 0x2a89e31482c418820c2),(769,p 0x2279a314824418820c2),(2308,p 0x79a294a)] [])
theorem t44486_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,0,7,6,3] [8] [] t44486 = true := by
  decide +kernel
def t44485 : CertTree := (.advance 8 10 t77709)
theorem t44485_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,8,6,3] [] [] t44485 = true := by
  dsimp only [t44485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77709_ok]
  decide +kernel
def t44484 : CertTree := (.advance 8 10 t77708)
theorem t44484_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,7,0,6,3] [] [] t44484 = true := by
  dsimp only [t44484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77708_ok]
  decide +kernel
def t44483 : CertTree := (.advance 8 10 t77707)
theorem t44483_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,7,0,6,3] [] [] t44483 = true := by
  dsimp only [t44483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77707_ok]
  decide +kernel
def t44482 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t44482_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,7,0,6,3] [] [] t44482 = true := by
  decide +kernel
def t44481 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t44481_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,0,6,3] [8] [] t44481 = true := by
  decide +kernel
def t44480 : CertTree := (.advance 8 10 t77706)
theorem t44480_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,8,6,3] [] [] t44480 = true := by
  dsimp only [t44480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77706_ok]
  decide +kernel
def t44479 : CertTree := (.advance 8 10 t77705)
theorem t44479_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,8,0,6,3] [] [] t44479 = true := by
  dsimp only [t44479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77705_ok]
  decide +kernel
def t44478 : CertTree := (.advance 8 10 t77704)
theorem t44478_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,0,0,6,3] [] [] t44478 = true := by
  dsimp only [t44478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77704_ok]
  decide +kernel
def t44477 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t44477_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,0,0,6,3] [] [] t44477 = true := by
  decide +kernel
def t44476 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t44476_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,0,6,3] [8] [] t44476 = true := by
  decide +kernel
def t22053 : CertTree := (.branch false t44910 [(2,t44911),(3,t44912),(5,t44913),(8,t44914)])
theorem t22053_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,5,0,7] [] [] t22053 = true := by
  dsimp only [t22053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44910_ok,t44911_ok,t44912_ok,t44913_ok,t44914_ok]
  decide +kernel
def t22052 : CertTree := (.branch false t44905 [(2,t44906),(3,t44907),(5,t44908),(9,t44909)])
theorem t22052_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,5,7,0] [] [] t22052 = true := by
  dsimp only [t22052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44905_ok,t44906_ok,t44907_ok,t44908_ok,t44909_ok]
  decide +kernel
def t22051 : CertTree := (.dual 10002 [(244,p 0x1554a4a0524e292612929134518828c2),(244,p 0xaaa5250292714930f34518828c2),(244,p 0xaaa5250292714930f2c518828c2),(975,p 0x2aa94940b1c318818c2)] [])
theorem t22051_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,6,5,0,0] [] [] t22051 = true := by
  decide +kernel
def t22050 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t22050_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,6,5,0,0] [] [] t22050 = true := by
  decide +kernel
def t22049 : CertTree := (.conflictDup 0 3 6 8)
theorem t22049_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,6,5,0,0] [] [] t22049 = true := by
  decide +kernel
def t22048 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22048_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,5,0,0] [7] [] t22048 = true := by
  decide +kernel
def t22047 : CertTree := (.advance 4 6 t44904)
theorem t22047_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,5,0,7] [] [] t22047 = true := by
  dsimp only [t22047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44904_ok]
  decide +kernel
def t22046 : CertTree := (.advance 4 6 t44903)
theorem t22046_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,5,7,0] [] [] t22046 = true := by
  dsimp only [t22046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44903_ok]
  decide +kernel
def t22045 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t22045_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,7,5,0,0] [] [] t22045 = true := by
  decide +kernel
def t22044 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t22044_ok : checkTreeNode 11 72 8 [1,3,0,7,2,6,0,5,0,0] [] [] t22044 = true := by
  decide +kernel
def t22043 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t22043_ok : checkTreeNode 11 72 8 [1,3,7,0,2,6,0,5,0,0] [] [] t22043 = true := by
  decide +kernel
def t22042 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t22042_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,5,0,0] [7] [] t22042 = true := by
  decide +kernel
def t22041 : CertTree := (.advance 3 5 t44902)
theorem t22041_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,5,0,7] [] [] t22041 = true := by
  dsimp only [t22041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44902_ok]
  decide +kernel
def t22040 : CertTree := (.dual 10000 [(282,p 0x15294914a4154c8314418834618830c2),(565,p 0x15294914a4154c831441882c518828c2),(170,p 0x15294914a4133c631431882c518828c2),(6102,p 0x5294)] [])
theorem t22040_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,5,7,0] [] [] t22040 = true := by
  decide +kernel
def t22039 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t22039_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,7,5,0,0] [] [] t22039 = true := by
  decide +kernel
def t22038 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t22038_ok : checkTreeNode 11 72 8 [1,3,0,6,2,7,0,5,0,0] [] [] t22038 = true := by
  decide +kernel
def t22037 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t22037_ok : checkTreeNode 11 72 8 [1,3,7,6,2,0,0,5,0,0] [] [] t22037 = true := by
  decide +kernel
def t22036 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t22036_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,5,0,0] [7] [] t22036 = true := by
  decide +kernel
def t22035 : CertTree := (.branch false t44897 [(3,t44898),(5,t44899),(6,t44900),(8,t44901)])
theorem t22035_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,5,0,7] [] [] t22035 = true := by
  dsimp only [t22035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44897_ok,t44898_ok,t44899_ok,t44900_ok,t44901_ok]
  decide +kernel
def t22034 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t22034_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,5,7,0] [] [] t22034 = true := by
  decide +kernel
def t22033 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t22033_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,7,5,0,0] [] [] t22033 = true := by
  decide +kernel
def t22032 : CertTree := (.conflictDup 1 3 4 6)
theorem t22032_ok : checkTreeNode 11 72 8 [1,3,6,0,2,7,0,5,0,0] [] [] t22032 = true := by
  decide +kernel
def t22031 : CertTree := (.conflictDup 1 3 3 5)
theorem t22031_ok : checkTreeNode 11 72 8 [1,3,6,7,2,0,0,5,0,0] [] [] t22031 = true := by
  decide +kernel
def t22030 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t22030_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,5,0,0] [7] [] t22030 = true := by
  decide +kernel
def t21790 : CertTree := (.branch false t44486 [(2,t44487),(4,t44488),(5,t44489),(6,t44490)])
theorem t21790_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,7,6,3] [] [] t21790 = true := by
  dsimp only [t21790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44486_ok,t44487_ok,t44488_ok,t44489_ok,t44490_ok]
  decide +kernel
def t21789 : CertTree := (.branch false t44481 [(2,t44482),(4,t44483),(5,t44484),(7,t44485)])
theorem t21789_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,7,0,6,3] [] [] t21789 = true := by
  dsimp only [t21789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44481_ok,t44482_ok,t44483_ok,t44484_ok,t44485_ok]
  decide +kernel
def t21788 : CertTree := (.branch false t44476 [(2,t44477),(4,t44478),(6,t44479),(7,t44480)])
theorem t21788_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,0,0,6,3] [] [] t21788 = true := by
  dsimp only [t21788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44476_ok,t44477_ok,t44478_ok,t44479_ok,t44480_ok]
  decide +kernel
def t21787 : CertTree := (.conflictDup 3 5 8 10)
theorem t21787_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,0,0,6,3] [] [] t21787 = true := by
  decide +kernel
def t21786 : CertTree := (.conflictDup 2 4 8 10)
theorem t21786_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,0,0,6,3] [] [] t21786 = true := by
  decide +kernel
def t21785 : CertTree := (.dual 10002 [(1667,p 0xaa279a314824418820c2),(3333,p 0x2279a294a)] [])
theorem t21785_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,0,6,3] [7] [] t21785 = true := by
  decide +kernel
def t8383 : CertTree := (.branch false t22048 [(2,t22049),(3,t22050),(5,t22051),(8,t22052),(9,t22053)])
theorem t8383_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,6,5,0,0] [] [] t8383 = true := by
  dsimp only [t8383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22048_ok,t22049_ok,t22050_ok,t22051_ok,t22052_ok,t22053_ok]
  decide +kernel
def t8382 : CertTree := (.branch false t22042 [(2,t22043),(3,t22044),(6,t22045),(8,t22046),(9,t22047)])
theorem t8382_ok : checkTreeNode 11 72 7 [1,3,0,0,2,6,0,5,0,0] [] [] t8382 = true := by
  dsimp only [t8382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22042_ok,t22043_ok,t22044_ok,t22045_ok,t22046_ok,t22047_ok]
  decide +kernel
def t8381 : CertTree := (.branch false t22036 [(2,t22037),(5,t22038),(6,t22039),(8,t22040),(9,t22041)])
theorem t8381_ok : checkTreeNode 11 72 7 [1,3,0,6,2,0,0,5,0,0] [] [] t8381 = true := by
  dsimp only [t8381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22036_ok,t22037_ok,t22038_ok,t22039_ok,t22040_ok,t22041_ok]
  decide +kernel
def t8380 : CertTree := (.branch false t22030 [(3,t22031),(5,t22032),(6,t22033),(8,t22034),(9,t22035)])
theorem t8380_ok : checkTreeNode 11 72 7 [1,3,6,0,2,0,0,5,0,0] [] [] t8380 = true := by
  dsimp only [t8380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22030_ok,t22031_ok,t22032_ok,t22033_ok,t22034_ok,t22035_ok]
  decide +kernel
def t8379 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t8379_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,5,0,0] [6] [] t8379 = true := by
  decide +kernel
def t8237 : CertTree := (.branch false t21785 [(2,t21786),(4,t21787),(5,t21788),(6,t21789),(7,t21790)])
theorem t8237_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,0,6,3] [] [] t8237 = true := by
  dsimp only [t8237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21785_ok,t21786_ok,t21787_ok,t21788_ok,t21789_ok,t21790_ok]
  decide +kernel
end Pure11L72
