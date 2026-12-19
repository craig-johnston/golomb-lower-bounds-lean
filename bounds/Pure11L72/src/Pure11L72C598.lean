import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229746 : CertTree := (.conflictDup 3 6 6 10)
theorem t229746_ok : checkTreeNode 11 72 17 [2,4,5,16,1,13,12,8,7,3] [] [] t229746 = true := by
  decide +kernel
def t229745 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229745_ok : checkTreeNode 11 72 17 [2,4,5,0,1,13,12,8,7,3] [16] [] t229745 = true := by
  decide +kernel
def t229744 : CertTree := (.conflictDup 3 6 6 9)
theorem t229744_ok : checkTreeNode 11 72 17 [2,11,6,14,1,9,16,5,3,4] [] [] t229744 = true := by
  decide +kernel
def t229743 : CertTree := (.dual 1 [] [])
theorem t229743_ok : checkTreeNode 11 72 17 [2,11,6,14,1,9,0,5,3,4] [16] [] t229743 = true := by
  decide +kernel
def t229742 : CertTree := (.conflictDup 2 4 7 10)
theorem t229742_ok : checkTreeNode 11 72 17 [2,6,11,12,1,9,5,16,3,4] [] [] t229742 = true := by
  decide +kernel
def t229741 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t229741_ok : checkTreeNode 11 72 17 [2,6,11,12,1,9,5,0,3,4] [16] [] t229741 = true := by
  decide +kernel
def t229740 : CertTree := (.conflictDup 2 4 7 10)
theorem t229740_ok : checkTreeNode 11 72 17 [2,8,11,12,1,5,9,16,3,4] [] [] t229740 = true := by
  decide +kernel
def t229739 : CertTree := (.dual 1 [] [])
theorem t229739_ok : checkTreeNode 11 72 17 [2,8,11,12,1,5,9,0,3,4] [16] [] t229739 = true := by
  decide +kernel
def t228312 : CertTree := (.branch false t229745 [(3,t229746)])
theorem t228312_ok : checkTreeNode 11 72 16 [2,4,5,0,1,13,12,8,7,3] [] [] t228312 = true := by
  dsimp only [t228312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229745_ok,t229746_ok]
  decide +kernel
def t228311 : CertTree := (.branch false t229743 [(6,t229744)])
theorem t228311_ok : checkTreeNode 11 72 16 [2,11,6,14,1,9,0,5,3,4] [] [] t228311 = true := by
  dsimp only [t228311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229743_ok,t229744_ok]
  decide +kernel
def t228310 : CertTree := (.branch false t229741 [(7,t229742)])
theorem t228310_ok : checkTreeNode 11 72 16 [2,6,11,12,1,9,5,0,3,4] [] [] t228310 = true := by
  dsimp only [t228310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229741_ok,t229742_ok]
  decide +kernel
def t228309 : CertTree := (.branch false t229739 [(7,t229740)])
theorem t228309_ok : checkTreeNode 11 72 16 [2,8,11,12,1,5,9,0,3,4] [] [] t228309 = true := by
  dsimp only [t228309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229739_ok,t229740_ok]
  decide +kernel
def t225418 : CertTree := (.advance 7 9 t228312)
theorem t225418_ok : checkTreeNode 11 72 15 [2,4,5,0,1,13,12,8,7,3] [] [] t225418 = true := by
  dsimp only [t225418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228312_ok]
  decide +kernel
def t225417 : CertTree := (.conflictDup 4 7 7 9)
theorem t225417_ok : checkTreeNode 11 72 15 [2,4,5,0,1,12,8,14,7,3] [] [] t225417 = true := by
  decide +kernel
def t225416 : CertTree := (.conflictDup 2 5 5 7)
theorem t225416_ok : checkTreeNode 11 72 15 [2,4,5,14,1,12,8,0,7,3] [] [] t225416 = true := by
  decide +kernel
def t225415 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t225415_ok : checkTreeNode 11 72 15 [2,4,5,0,1,12,8,0,7,3] [14] [] t225415 = true := by
  decide +kernel
def t225414 : CertTree := (.conflictDup 0 3 6 8)
theorem t225414_ok : checkTreeNode 11 72 15 [2,11,6,0,1,9,14,5,3,4] [] [] t225414 = true := by
  decide +kernel
def t225413 : CertTree := (.advance 3 5 t228311)
theorem t225413_ok : checkTreeNode 11 72 15 [2,11,6,14,1,9,0,5,3,4] [] [] t225413 = true := by
  dsimp only [t225413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228311_ok]
  decide +kernel
def t225412 : CertTree := (.dual 16 [(1,p 0xa92730939468c41852082902),(2,p 0x939c2908),(1,p 0x2908)] [])
theorem t225412_ok : checkTreeNode 11 72 15 [2,11,6,0,1,9,0,5,3,4] [14] [] t225412 = true := by
  decide +kernel
def t225411 : CertTree := (.advance 4 7 t228310)
theorem t225411_ok : checkTreeNode 11 72 15 [2,6,11,12,1,9,5,0,3,4] [] [] t225411 = true := by
  dsimp only [t225411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228310_ok]
  decide +kernel
def t225410 : CertTree := (.conflictDup 2 5 7 10)
theorem t225410_ok : checkTreeNode 11 72 15 [2,9,8,12,1,5,10,14,3,4] [] [] t225410 = true := by
  decide +kernel
def t225409 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225409_ok : checkTreeNode 11 72 15 [2,9,8,12,1,5,10,0,3,4] [14] [] t225409 = true := by
  decide +kernel
def t225408 : CertTree := (.advance 4 7 t228309)
theorem t225408_ok : checkTreeNode 11 72 15 [2,8,11,12,1,5,9,0,3,4] [] [] t225408 = true := by
  dsimp only [t225408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228309_ok]
  decide +kernel
def t219418 : CertTree := (.advance 4 6 t225418)
theorem t219418_ok : checkTreeNode 11 72 14 [2,4,5,0,1,13,12,8,7,3] [] [] t219418 = true := by
  dsimp only [t219418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225418_ok]
  decide +kernel
def t219417 : CertTree := (.conflictDup 2 4 7 10)
theorem t219417_ok : checkTreeNode 11 72 14 [2,4,5,13,1,0,12,8,7,3] [] [] t219417 = true := by
  decide +kernel
def t219416 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219416_ok : checkTreeNode 11 72 14 [2,4,5,0,1,0,12,8,7,3] [13] [] t219416 = true := by
  decide +kernel
def t219415 : CertTree := (.conflictDup 4 7 7 10)
theorem t219415_ok : checkTreeNode 11 72 14 [2,4,5,0,1,13,8,12,7,3] [] [] t219415 = true := by
  decide +kernel
def t219414 : CertTree := (.conflictDup 1 4 7 10)
theorem t219414_ok : checkTreeNode 11 72 14 [2,4,5,13,1,0,8,12,7,3] [] [] t219414 = true := by
  decide +kernel
def t219413 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219413_ok : checkTreeNode 11 72 14 [2,4,5,0,1,0,8,12,7,3] [13] [] t219413 = true := by
  decide +kernel
def t219412 : CertTree := (.branch false t225415 [(3,t225416),(7,t225417)])
theorem t219412_ok : checkTreeNode 11 72 14 [2,4,5,0,1,12,8,0,7,3] [] [] t219412 = true := by
  dsimp only [t219412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225415_ok,t225416_ok,t225417_ok]
  decide +kernel
def t219411 : CertTree := (.branch false t225412 [(3,t225413),(6,t225414)])
theorem t219411_ok : checkTreeNode 11 72 14 [2,11,6,0,1,9,0,5,3,4] [] [] t219411 = true := by
  dsimp only [t219411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225412_ok,t225413_ok,t225414_ok]
  decide +kernel
def t219410 : CertTree := (.conflictDup 4 6 6 8)
theorem t219410_ok : checkTreeNode 11 72 14 [2,6,0,10,1,13,5,9,3,4] [] [] t219410 = true := by
  decide +kernel
def t219409 : CertTree := (.conflictDup 0 3 6 10)
theorem t219409_ok : checkTreeNode 11 72 14 [2,6,13,10,1,0,5,9,3,4] [] [] t219409 = true := by
  decide +kernel
def t219408 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219408_ok : checkTreeNode 11 72 14 [2,6,0,10,1,0,5,9,3,4] [13] [] t219408 = true := by
  decide +kernel
def t219407 : CertTree := (.conflictDup 3 6 6 9)
theorem t219407_ok : checkTreeNode 11 72 14 [2,6,0,11,1,9,5,13,3,4] [] [] t219407 = true := by
  decide +kernel
def t219406 : CertTree := (.conflictDup 0 3 3 6)
theorem t219406_ok : checkTreeNode 11 72 14 [2,6,13,11,1,9,5,0,3,4] [] [] t219406 = true := by
  decide +kernel
def t219405 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t219405_ok : checkTreeNode 11 72 14 [2,6,0,11,1,9,5,0,3,4] [13] [] t219405 = true := by
  decide +kernel
def t219404 : CertTree := (.advance 5 7 t225411)
theorem t219404_ok : checkTreeNode 11 72 14 [2,6,11,12,1,9,5,0,3,4] [] [] t219404 = true := by
  dsimp only [t219404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225411_ok]
  decide +kernel
def t219403 : CertTree := (.conflictDup 5 7 7 9)
theorem t219403_ok : checkTreeNode 11 72 14 [2,6,0,9,1,11,5,13,3,4] [] [] t219403 = true := by
  decide +kernel
def t219402 : CertTree := (.conflictDup 0 3 3 6)
theorem t219402_ok : checkTreeNode 11 72 14 [2,6,13,9,1,11,5,0,3,4] [] [] t219402 = true := by
  decide +kernel
def t219401 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t219401_ok : checkTreeNode 11 72 14 [2,6,0,9,1,11,5,0,3,4] [13] [] t219401 = true := by
  decide +kernel
def t219400 : CertTree := (.conflictDup 0 3 6 8)
theorem t219400_ok : checkTreeNode 11 72 14 [2,10,9,0,1,5,13,8,3,4] [] [] t219400 = true := by
  decide +kernel
def t219399 : CertTree := (.conflictDup 1 3 3 6)
theorem t219399_ok : checkTreeNode 11 72 14 [2,10,9,13,1,5,0,8,3,4] [] [] t219399 = true := by
  decide +kernel
def t219398 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t219398_ok : checkTreeNode 11 72 14 [2,10,9,0,1,5,0,8,3,4] [13] [] t219398 = true := by
  decide +kernel
def t219397 : CertTree := (.branch false t225409 [(7,t225410)])
theorem t219397_ok : checkTreeNode 11 72 14 [2,9,8,12,1,5,10,0,3,4] [] [] t219397 = true := by
  dsimp only [t219397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225409_ok,t225410_ok]
  decide +kernel
def t219396 : CertTree := (.conflictDup 1 3 4 7)
theorem t219396_ok : checkTreeNode 11 72 14 [2,8,11,0,1,5,13,9,3,4] [] [] t219396 = true := by
  decide +kernel
def t219395 : CertTree := (.conflictDup 1 3 3 6)
theorem t219395_ok : checkTreeNode 11 72 14 [2,8,11,13,1,5,0,9,3,4] [] [] t219395 = true := by
  decide +kernel
def t219394 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t219394_ok : checkTreeNode 11 72 14 [2,8,11,0,1,5,0,9,3,4] [13] [] t219394 = true := by
  decide +kernel
def t219393 : CertTree := (.advance 5 7 t225408)
theorem t219393_ok : checkTreeNode 11 72 14 [2,8,11,12,1,5,9,0,3,4] [] [] t219393 = true := by
  dsimp only [t219393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225408_ok]
  decide +kernel
def t206123 : CertTree := (.branch false t219416 [(3,t219417),(5,t219418)])
theorem t206123_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,12,8,7,3] [] [] t206123 = true := by
  dsimp only [t206123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219416_ok,t219417_ok,t219418_ok]
  decide +kernel
def t206122 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t206122_ok : checkTreeNode 11 72 13 [2,4,5,0,1,12,0,8,7,3] [] [] t206122 = true := by
  decide +kernel
def t206121 : CertTree := (.conflictDup 2 5 7 10)
theorem t206121_ok : checkTreeNode 11 72 13 [2,4,5,12,1,0,0,8,7,3] [] [] t206121 = true := by
  decide +kernel
def t206120 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t206120_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,0,8,7,3] [12] [] t206120 = true := by
  decide +kernel
def t206119 : CertTree := (.branch false t219413 [(3,t219414),(5,t219415)])
theorem t206119_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,8,12,7,3] [] [] t206119 = true := by
  dsimp only [t206119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219413_ok,t219414_ok,t219415_ok]
  decide +kernel
def t206118 : CertTree := (.advance 4 6 t219412)
theorem t206118_ok : checkTreeNode 11 72 13 [2,4,5,0,1,12,8,0,7,3] [] [] t206118 = true := by
  dsimp only [t206118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219412_ok]
  decide +kernel
def t206117 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t206117_ok : checkTreeNode 11 72 13 [2,4,5,12,1,0,8,0,7,3] [] [] t206117 = true := by
  decide +kernel
def t206116 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t206116_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,8,0,7,3] [12] [] t206116 = true := by
  decide +kernel
def t206115 : CertTree := (.conflictDup 4 6 8 10)
theorem t206115_ok : checkTreeNode 11 72 13 [2,4,5,0,1,12,8,7,10,3] [] [] t206115 = true := by
  decide +kernel
def t206114 : CertTree := (.conflictDup 3 5 8 10)
theorem t206114_ok : checkTreeNode 11 72 13 [2,4,5,12,1,0,8,7,10,3] [] [] t206114 = true := by
  decide +kernel
def t206113 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t206113_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,8,7,10,3] [12] [] t206113 = true := by
  decide +kernel
def t206112 : CertTree := (.conflictDup 4 6 8 10)
theorem t206112_ok : checkTreeNode 11 72 13 [2,4,5,0,1,12,7,8,10,3] [] [] t206112 = true := by
  decide +kernel
def t206111 : CertTree := (.conflictDup 3 5 8 10)
theorem t206111_ok : checkTreeNode 11 72 13 [2,4,5,12,1,0,7,8,10,3] [] [] t206111 = true := by
  decide +kernel
def t206110 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t206110_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,7,8,10,3] [12] [] t206110 = true := by
  decide +kernel
def t206109 : CertTree := (.advance 0 2 t219411)
theorem t206109_ok : checkTreeNode 11 72 13 [2,11,6,0,1,9,0,5,3,4] [] [] t206109 = true := by
  dsimp only [t206109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219411_ok]
  decide +kernel
def t206108 : CertTree := (.branch false t219408 [(2,t219409),(5,t219410)])
theorem t206108_ok : checkTreeNode 11 72 13 [2,6,0,10,1,0,5,9,3,4] [] [] t206108 = true := by
  dsimp only [t206108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219408_ok,t219409_ok,t219410_ok]
  decide +kernel
def t206107 : CertTree := (.branch false t219405 [(2,t219406),(7,t219407)])
theorem t206107_ok : checkTreeNode 11 72 13 [2,6,0,11,1,9,5,0,3,4] [] [] t206107 = true := by
  dsimp only [t206107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219405_ok,t219406_ok,t219407_ok]
  decide +kernel
def t206106 : CertTree := (.conflictDup 0 3 7 10)
theorem t206106_ok : checkTreeNode 11 72 13 [2,6,11,0,1,9,5,12,3,4] [] [] t206106 = true := by
  decide +kernel
def t206105 : CertTree := (.advance 3 5 t219404)
theorem t206105_ok : checkTreeNode 11 72 13 [2,6,11,12,1,9,5,0,3,4] [] [] t206105 = true := by
  dsimp only [t206105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219404_ok]
  decide +kernel
def t206104 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t206104_ok : checkTreeNode 11 72 13 [2,6,11,0,1,9,5,0,3,4] [12] [] t206104 = true := by
  decide +kernel
def t206103 : CertTree := (.conflictDup 4 7 7 10)
theorem t206103_ok : checkTreeNode 11 72 13 [2,6,0,9,1,12,5,11,3,4] [] [] t206103 = true := by
  decide +kernel
def t206102 : CertTree := (.conflictDup 1 3 7 10)
theorem t206102_ok : checkTreeNode 11 72 13 [2,6,12,9,1,0,5,11,3,4] [] [] t206102 = true := by
  decide +kernel
def t206101 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t206101_ok : checkTreeNode 11 72 13 [2,6,0,9,1,0,5,11,3,4] [12] [] t206101 = true := by
  decide +kernel
def t206100 : CertTree := (.branch false t219401 [(2,t219402),(7,t219403)])
theorem t206100_ok : checkTreeNode 11 72 13 [2,6,0,9,1,11,5,0,3,4] [] [] t206100 = true := by
  dsimp only [t206100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219401_ok,t219402_ok,t219403_ok]
  decide +kernel
def t206099 : CertTree := (.conflictDup 0 3 7 10)
theorem t206099_ok : checkTreeNode 11 72 13 [2,6,11,9,1,0,5,12,3,4] [] [] t206099 = true := by
  decide +kernel
def t206098 : CertTree := (.conflictDup 1 3 5 7)
theorem t206098_ok : checkTreeNode 11 72 13 [2,6,11,9,1,12,5,0,3,4] [] [] t206098 = true := by
  decide +kernel
def t206097 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t206097_ok : checkTreeNode 11 72 13 [2,6,11,9,1,0,5,0,3,4] [12] [] t206097 = true := by
  decide +kernel
def t206096 : CertTree := (.conflictDup 2 4 7 10)
theorem t206096_ok : checkTreeNode 11 72 13 [2,6,9,10,1,0,5,12,3,4] [] [] t206096 = true := by
  decide +kernel
def t206095 : CertTree := (.conflictDup 0 3 5 7)
theorem t206095_ok : checkTreeNode 11 72 13 [2,6,9,10,1,12,5,0,3,4] [] [] t206095 = true := by
  decide +kernel
def t206094 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206094_ok : checkTreeNode 11 72 13 [2,6,9,10,1,0,5,0,3,4] [12] [] t206094 = true := by
  decide +kernel
def t206093 : CertTree := (.branch false t219398 [(3,t219399),(6,t219400)])
theorem t206093_ok : checkTreeNode 11 72 13 [2,10,9,0,1,5,0,8,3,4] [] [] t206093 = true := by
  dsimp only [t206093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219398_ok,t219399_ok,t219400_ok]
  decide +kernel
def t206092 : CertTree := (.conflictDup 1 3 7 10)
theorem t206092_ok : checkTreeNode 11 72 13 [2,9,10,0,1,5,8,12,3,4] [] [] t206092 = true := by
  decide +kernel
def t206091 : CertTree := (.conflictDup 3 5 5 7)
theorem t206091_ok : checkTreeNode 11 72 13 [2,9,10,12,1,5,8,0,3,4] [] [] t206091 = true := by
  decide +kernel
def t206090 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e2906),(5000,p 0x2108)] [])
theorem t206090_ok : checkTreeNode 11 72 13 [2,9,10,0,1,5,8,0,3,4] [12] [] t206090 = true := by
  decide +kernel
def t206089 : CertTree := (.conflictDup 2 5 7 10)
theorem t206089_ok : checkTreeNode 11 72 13 [2,11,10,8,1,5,0,12,3,4] [] [] t206089 = true := by
  decide +kernel
def t206088 : CertTree := (.conflictDup 2 4 4 7)
theorem t206088_ok : checkTreeNode 11 72 13 [2,11,10,8,1,5,12,0,3,4] [] [] t206088 = true := by
  decide +kernel
def t206087 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t206087_ok : checkTreeNode 11 72 13 [2,11,10,8,1,5,0,0,3,4] [12] [] t206087 = true := by
  decide +kernel
def t206086 : CertTree := (.conflictDup 0 3 7 10)
theorem t206086_ok : checkTreeNode 11 72 13 [2,9,8,0,1,5,10,12,3,4] [] [] t206086 = true := by
  decide +kernel
def t206085 : CertTree := (.advance 3 5 t219397)
theorem t206085_ok : checkTreeNode 11 72 13 [2,9,8,12,1,5,10,0,3,4] [] [] t206085 = true := by
  dsimp only [t206085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219397_ok]
  decide +kernel
def t206084 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t206084_ok : checkTreeNode 11 72 13 [2,9,8,0,1,5,10,0,3,4] [12] [] t206084 = true := by
  decide +kernel
def t206083 : CertTree := (.branch false t219394 [(3,t219395),(6,t219396)])
theorem t206083_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,0,9,3,4] [] [] t206083 = true := by
  dsimp only [t206083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219394_ok,t219395_ok,t219396_ok]
  decide +kernel
def t206082 : CertTree := (.conflictDup 1 3 7 10)
theorem t206082_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,9,12,3,4] [] [] t206082 = true := by
  decide +kernel
def t206081 : CertTree := (.advance 3 5 t219393)
theorem t206081_ok : checkTreeNode 11 72 13 [2,8,11,12,1,5,9,0,3,4] [] [] t206081 = true := by
  dsimp only [t206081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219393_ok]
  decide +kernel
def t206080 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t206080_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,9,0,3,4] [12] [] t206080 = true := by
  decide +kernel
def t206079 : CertTree := (.conflictDup 4 7 7 10)
theorem t206079_ok : checkTreeNode 11 72 13 [2,8,9,0,1,5,12,11,3,4] [] [] t206079 = true := by
  decide +kernel
def t206078 : CertTree := (.conflictDup 3 6 7 10)
theorem t206078_ok : checkTreeNode 11 72 13 [2,8,9,12,1,5,0,11,3,4] [] [] t206078 = true := by
  decide +kernel
def t206077 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206077_ok : checkTreeNode 11 72 13 [2,8,9,0,1,5,0,11,3,4] [12] [] t206077 = true := by
  decide +kernel
def t181343 : CertTree := (.branch false t206120 [(3,t206121),(5,t206122),(6,t206123)])
theorem t181343_ok : checkTreeNode 11 72 12 [2,4,5,0,1,0,0,8,7,3] [] [] t181343 = true := by
  dsimp only [t181343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206120_ok,t206121_ok,t206122_ok,t206123_ok]
  decide +kernel
def t181342 : CertTree := (.branch false t206116 [(3,t206117),(5,t206118),(7,t206119)])
theorem t181342_ok : checkTreeNode 11 72 12 [2,4,5,0,1,0,8,0,7,3] [] [] t181342 = true := by
  dsimp only [t181342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206116_ok,t206117_ok,t206118_ok,t206119_ok]
  decide +kernel
def t181341 : CertTree := (.branch false t206113 [(3,t206114),(5,t206115)])
theorem t181341_ok : checkTreeNode 11 72 12 [2,4,5,0,1,0,8,7,10,3] [] [] t181341 = true := by
  dsimp only [t181341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206113_ok,t206114_ok,t206115_ok]
  decide +kernel
def t181340 : CertTree := (.branch false t206110 [(3,t206111),(5,t206112)])
theorem t181340_ok : checkTreeNode 11 72 12 [2,4,5,0,1,0,7,8,10,3] [] [] t181340 = true := by
  dsimp only [t181340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206110_ok,t206111_ok,t206112_ok]
  decide +kernel
def t181339 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t181339_ok : checkTreeNode 11 72 12 [2,0,6,0,1,9,11,5,3,4] [] [] t181339 = true := by
  decide +kernel
def t181338 : CertTree := (.conflictDup 3 5 7 10)
theorem t181338_ok : checkTreeNode 11 72 12 [2,0,6,11,1,9,0,5,3,4] [] [] t181338 = true := by
  decide +kernel
def t181337 : CertTree := (.advance 7 10 t206109)
theorem t181337_ok : checkTreeNode 11 72 12 [2,11,6,0,1,9,0,5,3,4] [] [] t181337 = true := by
  dsimp only [t181337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206109_ok]
  decide +kernel
def t181336 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181336_ok : checkTreeNode 11 72 12 [2,0,6,0,1,9,0,5,3,4] [11] [] t181336 = true := by
  decide +kernel
def t181335 : CertTree := (.conflictDup 0 3 7 10)
theorem t181335_ok : checkTreeNode 11 72 12 [2,10,6,0,1,8,5,11,3,4] [] [] t181335 = true := by
  decide +kernel
def t181334 : CertTree := (.conflictDup 0 2 3 5)
theorem t181334_ok : checkTreeNode 11 72 12 [2,10,6,11,1,8,5,0,3,4] [] [] t181334 = true := by
  decide +kernel
def t181333 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t181333_ok : checkTreeNode 11 72 12 [2,10,6,0,1,8,5,0,3,4] [11] [] t181333 = true := by
  decide +kernel
def t181332 : CertTree := (.advance 7 9 t206108)
theorem t181332_ok : checkTreeNode 11 72 12 [2,6,0,10,1,0,5,9,3,4] [] [] t181332 = true := by
  dsimp only [t181332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206108_ok]
  decide +kernel
def t181331 : CertTree := (.conflictDup 5 7 7 9)
theorem t181331_ok : checkTreeNode 11 72 12 [2,6,0,0,1,9,5,11,3,4] [] [] t181331 = true := by
  decide +kernel
def t181330 : CertTree := (.advance 3 5 t206107)
theorem t181330_ok : checkTreeNode 11 72 12 [2,6,0,11,1,9,5,0,3,4] [] [] t181330 = true := by
  dsimp only [t181330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206107_ok]
  decide +kernel
def t181329 : CertTree := (.branch false t206104 [(3,t206105),(7,t206106)])
theorem t181329_ok : checkTreeNode 11 72 12 [2,6,11,0,1,9,5,0,3,4] [] [] t181329 = true := by
  dsimp only [t181329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206104_ok,t206105_ok,t206106_ok]
  decide +kernel
def t181328 : CertTree := (.dual 10005 [(556,p 0x2a520e290614828f34618830c2),(555,p 0x14840d1c318818c2),(556,p 0x14840b1c318818c2)] [])
theorem t181328_ok : checkTreeNode 11 72 12 [2,6,0,0,1,9,5,0,3,4] [11] [] t181328 = true := by
  decide +kernel
def t181327 : CertTree := (.branch false t206101 [(2,t206102),(5,t206103)])
theorem t181327_ok : checkTreeNode 11 72 12 [2,6,0,9,1,0,5,11,3,4] [] [] t181327 = true := by
  dsimp only [t181327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206101_ok,t206102_ok,t206103_ok]
  decide +kernel
def t181326 : CertTree := (.advance 4 6 t206100)
theorem t181326_ok : checkTreeNode 11 72 12 [2,6,0,9,1,11,5,0,3,4] [] [] t181326 = true := by
  dsimp only [t181326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206100_ok]
  decide +kernel
def t181325 : CertTree := (.branch false t206097 [(5,t206098),(7,t206099)])
theorem t181325_ok : checkTreeNode 11 72 12 [2,6,11,9,1,0,5,0,3,4] [] [] t181325 = true := by
  dsimp only [t181325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206097_ok,t206098_ok,t206099_ok]
  decide +kernel
def t181324 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181324_ok : checkTreeNode 11 72 12 [2,6,0,9,1,0,5,0,3,4] [11] [] t181324 = true := by
  decide +kernel
def t181323 : CertTree := (.branch false t206094 [(5,t206095),(7,t206096)])
theorem t181323_ok : checkTreeNode 11 72 12 [2,6,9,10,1,0,5,0,3,4] [] [] t181323 = true := by
  dsimp only [t181323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206094_ok,t206095_ok,t206096_ok]
  decide +kernel
def t181322 : CertTree := (.advance 0 2 t206093)
theorem t181322_ok : checkTreeNode 11 72 12 [2,10,9,0,1,5,0,8,3,4] [] [] t181322 = true := by
  dsimp only [t181322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206093_ok]
  decide +kernel
def t181321 : CertTree := (.conflictDup 4 7 7 9)
theorem t181321_ok : checkTreeNode 11 72 12 [2,10,9,0,1,5,8,11,3,4] [] [] t181321 = true := by
  decide +kernel
def t181320 : CertTree := (.conflictDup 0 2 3 5)
theorem t181320_ok : checkTreeNode 11 72 12 [2,10,9,11,1,5,8,0,3,4] [] [] t181320 = true := by
  decide +kernel
def t181319 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t181319_ok : checkTreeNode 11 72 12 [2,10,9,0,1,5,8,0,3,4] [11] [] t181319 = true := by
  decide +kernel
def t181318 : CertTree := (.branch false t206090 [(3,t206091),(7,t206092)])
theorem t181318_ok : checkTreeNode 11 72 12 [2,9,10,0,1,5,8,0,3,4] [] [] t181318 = true := by
  dsimp only [t181318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206090_ok,t206091_ok,t206092_ok]
  decide +kernel
def t181317 : CertTree := (.conflictDup 2 4 7 10)
theorem t181317_ok : checkTreeNode 11 72 12 [2,0,10,8,1,5,0,11,3,4] [] [] t181317 = true := by
  decide +kernel
def t181316 : CertTree := (.dual 2 [(1,p 0x25080a1082)] [])
theorem t181316_ok : checkTreeNode 11 72 12 [2,0,10,8,1,5,11,0,3,4] [] [] t181316 = true := by
  decide +kernel
def t181315 : CertTree := (.branch false t206087 [(6,t206088),(7,t206089)])
theorem t181315_ok : checkTreeNode 11 72 12 [2,11,10,8,1,5,0,0,3,4] [] [] t181315 = true := by
  dsimp only [t181315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206087_ok,t206088_ok,t206089_ok]
  decide +kernel
def t181314 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t181314_ok : checkTreeNode 11 72 12 [2,0,10,8,1,5,0,0,3,4] [11] [] t181314 = true := by
  decide +kernel
def t181313 : CertTree := (.conflictDup 1 3 7 10)
theorem t181313_ok : checkTreeNode 11 72 12 [2,10,8,0,1,5,9,11,3,4] [] [] t181313 = true := by
  decide +kernel
def t181312 : CertTree := (.conflictDup 0 2 3 5)
theorem t181312_ok : checkTreeNode 11 72 12 [2,10,8,11,1,5,9,0,3,4] [] [] t181312 = true := by
  decide +kernel
def t181311 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t181311_ok : checkTreeNode 11 72 12 [2,10,8,0,1,5,9,0,3,4] [11] [] t181311 = true := by
  decide +kernel
def t181310 : CertTree := (.branch false t206084 [(3,t206085),(7,t206086)])
theorem t181310_ok : checkTreeNode 11 72 12 [2,9,8,0,1,5,10,0,3,4] [] [] t181310 = true := by
  dsimp only [t181310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206084_ok,t206085_ok,t206086_ok]
  decide +kernel
def t181309 : CertTree := (.conflictDup 5 7 7 10)
theorem t181309_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,11,9,3,4] [] [] t181309 = true := by
  decide +kernel
def t181308 : CertTree := (.conflictDup 3 5 7 9)
theorem t181308_ok : checkTreeNode 11 72 12 [2,8,0,11,1,5,0,9,3,4] [] [] t181308 = true := by
  decide +kernel
def t181307 : CertTree := (.advance 7 9 t206083)
theorem t181307_ok : checkTreeNode 11 72 12 [2,8,11,0,1,5,0,9,3,4] [] [] t181307 = true := by
  dsimp only [t181307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206083_ok]
  decide +kernel
def t181306 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181306_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,0,9,3,4] [11] [] t181306 = true := by
  decide +kernel
def t181305 : CertTree := (.conflictDup 5 7 7 9)
theorem t181305_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,9,11,3,4] [] [] t181305 = true := by
  decide +kernel
def t181304 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t181304_ok : checkTreeNode 11 72 12 [2,8,0,11,1,5,9,0,3,4] [] [] t181304 = true := by
  decide +kernel
def t181303 : CertTree := (.branch false t206080 [(3,t206081),(7,t206082)])
theorem t181303_ok : checkTreeNode 11 72 12 [2,8,11,0,1,5,9,0,3,4] [] [] t181303 = true := by
  dsimp only [t181303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206080_ok,t206081_ok,t206082_ok]
  decide +kernel
def t181302 : CertTree := (.dual 10000 [(3333,p 0x14840b1c318818c2),(3334,p 0x2108)] [])
theorem t181302_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,9,0,3,4] [11] [] t181302 = true := by
  decide +kernel
def t181301 : CertTree := (.branch false t206077 [(3,t206078),(6,t206079)])
theorem t181301_ok : checkTreeNode 11 72 12 [2,8,9,0,1,5,0,11,3,4] [] [] t181301 = true := by
  dsimp only [t181301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206077_ok,t206078_ok,t206079_ok]
  decide +kernel
def t181300 : CertTree := (.conflictDup 1 3 4 7)
theorem t181300_ok : checkTreeNode 11 72 12 [2,8,9,0,1,5,11,0,3,4] [] [] t181300 = true := by
  decide +kernel
def t181299 : CertTree := (.conflictDup 1 3 3 6)
theorem t181299_ok : checkTreeNode 11 72 12 [2,8,9,11,1,5,0,0,3,4] [] [] t181299 = true := by
  decide +kernel
def t181298 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t181298_ok : checkTreeNode 11 72 12 [2,8,9,0,1,5,0,0,3,4] [11] [] t181298 = true := by
  decide +kernel
def t147844 : CertTree := (.advance 0 3 t181343)
theorem t147844_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,0,8,7,3] [] [] t147844 = true := by
  dsimp only [t147844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181343_ok]
  decide +kernel
def t147843 : CertTree := (.advance 0 3 t181342)
theorem t147843_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,8,0,7,3] [] [] t147843 = true := by
  dsimp only [t147843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181342_ok]
  decide +kernel
def t147842 : CertTree := (.advance 0 3 t181341)
theorem t147842_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,8,7,10,3] [] [] t147842 = true := by
  dsimp only [t147842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181341_ok]
  decide +kernel
def t147841 : CertTree := (.conflictDup 0 3 4 6)
theorem t147841_ok : checkTreeNode 11 72 11 [2,4,5,0,1,10,8,7,0,3] [] [] t147841 = true := by
  decide +kernel
def t147840 : CertTree := (.conflictDup 2 4 6 8)
theorem t147840_ok : checkTreeNode 11 72 11 [2,4,5,10,1,0,8,7,0,3] [] [] t147840 = true := by
  decide +kernel
def t147839 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147839_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,8,7,0,3] [10] [] t147839 = true := by
  decide +kernel
def t147838 : CertTree := (.advance 0 3 t181340)
theorem t147838_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,7,8,10,3] [] [] t147838 = true := by
  dsimp only [t147838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181340_ok]
  decide +kernel
def t147837 : CertTree := (.conflictDup 0 3 4 6)
theorem t147837_ok : checkTreeNode 11 72 11 [2,4,5,0,1,10,7,8,0,3] [] [] t147837 = true := by
  decide +kernel
def t147836 : CertTree := (.conflictDup 2 4 6 8)
theorem t147836_ok : checkTreeNode 11 72 11 [2,4,5,10,1,0,7,8,0,3] [] [] t147836 = true := by
  decide +kernel
def t147835 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147835_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,7,8,0,3] [10] [] t147835 = true := by
  decide +kernel
def t147834 : CertTree := (.branch false t181336 [(1,t181337),(3,t181338),(6,t181339)])
theorem t147834_ok : checkTreeNode 11 72 11 [2,0,6,0,1,9,0,5,3,4] [] [] t147834 = true := by
  dsimp only [t147834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181336_ok,t181337_ok,t181338_ok,t181339_ok]
  decide +kernel
def t147833 : CertTree := (.conflictDup 5 7 7 9)
theorem t147833_ok : checkTreeNode 11 72 11 [2,0,6,0,1,8,5,10,3,4] [] [] t147833 = true := by
  decide +kernel
def t147832 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051a3082),(715,p 0x25080e1882)] [])
theorem t147832_ok : checkTreeNode 11 72 11 [2,0,6,10,1,8,5,0,3,4] [] [] t147832 = true := by
  decide +kernel
def t147831 : CertTree := (.branch false t181333 [(3,t181334),(7,t181335)])
theorem t147831_ok : checkTreeNode 11 72 11 [2,10,6,0,1,8,5,0,3,4] [] [] t147831 = true := by
  dsimp only [t147831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181333_ok,t181334_ok,t181335_ok]
  decide +kernel
def t147830 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147830_ok : checkTreeNode 11 72 11 [2,0,6,0,1,8,5,0,3,4] [10] [] t147830 = true := by
  decide +kernel
def t147829 : CertTree := (.conflictDup 2 5 6 8)
theorem t147829_ok : checkTreeNode 11 72 11 [2,0,6,8,1,0,5,10,3,4] [] [] t147829 = true := by
  decide +kernel
def t147828 : CertTree := (.conflictDup 2 5 5 7)
theorem t147828_ok : checkTreeNode 11 72 11 [2,0,6,8,1,10,5,0,3,4] [] [] t147828 = true := by
  decide +kernel
def t147827 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147827_ok : checkTreeNode 11 72 11 [2,10,6,8,1,0,5,0,3,4] [] [] t147827 = true := by
  decide +kernel
def t147826 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147826_ok : checkTreeNode 11 72 11 [2,0,6,8,1,0,5,0,3,4] [10] [] t147826 = true := by
  decide +kernel
def t147825 : CertTree := (.conflictDup 4 7 7 10)
theorem t147825_ok : checkTreeNode 11 72 11 [2,6,0,0,1,10,5,9,3,4] [] [] t147825 = true := by
  decide +kernel
def t147824 : CertTree := (.advance 3 5 t181332)
theorem t147824_ok : checkTreeNode 11 72 11 [2,6,0,10,1,0,5,9,3,4] [] [] t147824 = true := by
  dsimp only [t147824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181332_ok]
  decide +kernel
def t147823 : CertTree := (.conflictDup 1 3 7 10)
theorem t147823_ok : checkTreeNode 11 72 11 [2,6,10,0,1,0,5,9,3,4] [] [] t147823 = true := by
  decide +kernel
def t147822 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147822_ok : checkTreeNode 11 72 11 [2,6,0,0,1,0,5,9,3,4] [10] [] t147822 = true := by
  decide +kernel
def t147821 : CertTree := (.branch false t181328 [(2,t181329),(3,t181330),(7,t181331)])
theorem t147821_ok : checkTreeNode 11 72 11 [2,6,0,0,1,9,5,0,3,4] [] [] t147821 = true := by
  dsimp only [t147821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181328_ok,t181329_ok,t181330_ok,t181331_ok]
  decide +kernel
def t147820 : CertTree := (.branch false t181324 [(2,t181325),(5,t181326),(7,t181327)])
theorem t147820_ok : checkTreeNode 11 72 11 [2,6,0,9,1,0,5,0,3,4] [] [] t147820 = true := by
  dsimp only [t147820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181324_ok,t181325_ok,t181326_ok,t181327_ok]
  decide +kernel
def t147819 : CertTree := (.conflictDup 0 3 7 10)
theorem t147819_ok : checkTreeNode 11 72 11 [2,6,9,0,1,0,5,10,3,4] [] [] t147819 = true := by
  decide +kernel
def t147818 : CertTree := (.conflictDup 1 3 5 7)
theorem t147818_ok : checkTreeNode 11 72 11 [2,6,9,0,1,10,5,0,3,4] [] [] t147818 = true := by
  decide +kernel
def t147817 : CertTree := (.advance 3 5 t181323)
theorem t147817_ok : checkTreeNode 11 72 11 [2,6,9,10,1,0,5,0,3,4] [] [] t147817 = true := by
  dsimp only [t147817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181323_ok]
  decide +kernel
def t147816 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t147816_ok : checkTreeNode 11 72 11 [2,6,9,0,1,0,5,0,3,4] [10] [] t147816 = true := by
  decide +kernel
def t147815 : CertTree := (.conflictDup 5 7 7 10)
theorem t147815_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,10,8,3,4] [] [] t147815 = true := by
  decide +kernel
def t147814 : CertTree := (.conflictDup 3 5 7 9)
theorem t147814_ok : checkTreeNode 11 72 11 [2,0,9,10,1,5,0,8,3,4] [] [] t147814 = true := by
  decide +kernel
def t147813 : CertTree := (.advance 7 9 t181322)
theorem t147813_ok : checkTreeNode 11 72 11 [2,10,9,0,1,5,0,8,3,4] [] [] t147813 = true := by
  dsimp only [t147813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181322_ok]
  decide +kernel
def t147812 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147812_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,0,8,3,4] [10] [] t147812 = true := by
  decide +kernel
def t147811 : CertTree := (.conflictDup 5 7 7 9)
theorem t147811_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,8,10,3,4] [] [] t147811 = true := by
  decide +kernel
def t147810 : CertTree := (.dual 5003 [(278,p 0xa94838a418520a25041a3082),(1111,p 0x21080a1082)] [])
theorem t147810_ok : checkTreeNode 11 72 11 [2,0,9,10,1,5,8,0,3,4] [] [] t147810 = true := by
  decide +kernel
def t147809 : CertTree := (.branch false t181319 [(3,t181320),(7,t181321)])
theorem t147809_ok : checkTreeNode 11 72 11 [2,10,9,0,1,5,8,0,3,4] [] [] t147809 = true := by
  dsimp only [t147809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181319_ok,t181320_ok,t181321_ok]
  decide +kernel
def t147808 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147808_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,8,0,3,4] [10] [] t147808 = true := by
  decide +kernel
def t147807 : CertTree := (.conflictDup 5 7 7 9)
theorem t147807_ok : checkTreeNode 11 72 11 [2,9,0,0,1,5,8,10,3,4] [] [] t147807 = true := by
  decide +kernel
def t147806 : CertTree := (.conflictDup 0 2 3 5)
theorem t147806_ok : checkTreeNode 11 72 11 [2,9,0,10,1,5,8,0,3,4] [] [] t147806 = true := by
  decide +kernel
def t147805 : CertTree := (.advance 0 2 t181318)
theorem t147805_ok : checkTreeNode 11 72 11 [2,9,10,0,1,5,8,0,3,4] [] [] t147805 = true := by
  dsimp only [t147805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181318_ok]
  decide +kernel
def t147804 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t147804_ok : checkTreeNode 11 72 11 [2,9,0,0,1,5,8,0,3,4] [10] [] t147804 = true := by
  decide +kernel
def t147803 : CertTree := (.dual 4 [(1,p 0x78e730739458a1082),(1,p 0x739c38a1082)] [])
theorem t147803_ok : checkTreeNode 11 72 11 [2,0,0,8,1,5,0,10,3,4] [] [] t147803 = true := by
  decide +kernel
def t147802 : CertTree := (.dual 5003 [(278,p 0x2a520e290614828941079a3082),(1111,p 0x842038a1082)] [])
theorem t147802_ok : checkTreeNode 11 72 11 [2,0,0,8,1,5,10,0,3,4] [] [] t147802 = true := by
  decide +kernel
def t147801 : CertTree := (.branch false t181314 [(1,t181315),(6,t181316),(7,t181317)])
theorem t147801_ok : checkTreeNode 11 72 11 [2,0,10,8,1,5,0,0,3,4] [] [] t147801 = true := by
  dsimp only [t147801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181314_ok,t181315_ok,t181316_ok,t181317_ok]
  decide +kernel
def t147800 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t147800_ok : checkTreeNode 11 72 11 [2,10,0,8,1,5,0,0,3,4] [] [] t147800 = true := by
  decide +kernel
def t147799 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t147799_ok : checkTreeNode 11 72 11 [2,0,0,8,1,5,0,0,3,4] [10] [] t147799 = true := by
  decide +kernel
def t147798 : CertTree := (.conflictDup 4 7 7 10)
theorem t147798_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,10,9,3,4] [] [] t147798 = true := by
  decide +kernel
def t147797 : CertTree := (.conflictDup 3 6 7 10)
theorem t147797_ok : checkTreeNode 11 72 11 [2,0,8,10,1,5,0,9,3,4] [] [] t147797 = true := by
  decide +kernel
def t147796 : CertTree := (.conflictDup 0 2 7 9)
theorem t147796_ok : checkTreeNode 11 72 11 [2,10,8,0,1,5,0,9,3,4] [] [] t147796 = true := by
  decide +kernel
def t147795 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147795_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,0,9,3,4] [10] [] t147795 = true := by
  decide +kernel
def t147794 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t147794_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,9,10,3,4] [] [] t147794 = true := by
  decide +kernel
def t147793 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051a3082),(715,p 0x25080e1882)] [])
theorem t147793_ok : checkTreeNode 11 72 11 [2,0,8,10,1,5,9,0,3,4] [] [] t147793 = true := by
  decide +kernel
def t147792 : CertTree := (.branch false t181311 [(3,t181312),(7,t181313)])
theorem t147792_ok : checkTreeNode 11 72 11 [2,10,8,0,1,5,9,0,3,4] [] [] t147792 = true := by
  dsimp only [t147792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181311_ok,t181312_ok,t181313_ok]
  decide +kernel
def t147791 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147791_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,9,0,3,4] [10] [] t147791 = true := by
  decide +kernel
def t147790 : CertTree := (.conflictDup 1 3 7 10)
theorem t147790_ok : checkTreeNode 11 72 11 [2,9,8,0,1,5,0,10,3,4] [] [] t147790 = true := by
  decide +kernel
def t147789 : CertTree := (.advance 0 2 t181310)
theorem t147789_ok : checkTreeNode 11 72 11 [2,9,8,0,1,5,10,0,3,4] [] [] t147789 = true := by
  dsimp only [t147789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181310_ok]
  decide +kernel
def t147788 : CertTree := (.conflictDup 0 2 3 5)
theorem t147788_ok : checkTreeNode 11 72 11 [2,9,8,10,1,5,0,0,3,4] [] [] t147788 = true := by
  decide +kernel
def t147787 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t147787_ok : checkTreeNode 11 72 11 [2,9,8,0,1,5,0,0,3,4] [10] [] t147787 = true := by
  decide +kernel
def t147786 : CertTree := (.branch false t181306 [(2,t181307),(3,t181308),(6,t181309)])
theorem t147786_ok : checkTreeNode 11 72 11 [2,8,0,0,1,5,0,9,3,4] [] [] t147786 = true := by
  dsimp only [t147786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181306_ok,t181307_ok,t181308_ok,t181309_ok]
  decide +kernel
def t147785 : CertTree := (.branch false t181302 [(2,t181303),(3,t181304),(7,t181305)])
theorem t147785_ok : checkTreeNode 11 72 11 [2,8,0,0,1,5,9,0,3,4] [] [] t147785 = true := by
  dsimp only [t147785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181302_ok,t181303_ok,t181304_ok,t181305_ok]
  decide +kernel
def t147784 : CertTree := (.branch false t181298 [(3,t181299),(6,t181300),(7,t181301)])
theorem t147784_ok : checkTreeNode 11 72 11 [2,8,9,0,1,5,0,0,3,4] [] [] t147784 = true := by
  dsimp only [t147784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181298_ok,t181299_ok,t181300_ok,t181301_ok]
  decide +kernel
def t108560 : CertTree := (.advance 8 10 t147844)
theorem t108560_ok : checkTreeNode 11 72 10 [2,4,5,0,1,0,0,8,7,3] [] [] t108560 = true := by
  dsimp only [t108560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147844_ok]
  decide +kernel
def t108559 : CertTree := (.advance 8 10 t147843)
theorem t108559_ok : checkTreeNode 11 72 10 [2,4,5,0,1,0,8,0,7,3] [] [] t108559 = true := by
  dsimp only [t108559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147843_ok]
  decide +kernel
def t108558 : CertTree := (.branch false t147839 [(3,t147840),(5,t147841),(8,t147842)])
theorem t108558_ok : checkTreeNode 11 72 10 [2,4,5,0,1,0,8,7,0,3] [] [] t108558 = true := by
  dsimp only [t108558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147839_ok,t147840_ok,t147841_ok,t147842_ok]
  decide +kernel
def t108557 : CertTree := (.branch false t147835 [(3,t147836),(5,t147837),(8,t147838)])
theorem t108557_ok : checkTreeNode 11 72 10 [2,4,5,0,1,0,7,8,0,3] [] [] t108557 = true := by
  dsimp only [t108557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147835_ok,t147836_ok,t147837_ok,t147838_ok]
  decide +kernel
def t108556 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t108556_ok : checkTreeNode 11 72 10 [2,0,6,0,1,0,9,5,3,4] [] [] t108556 = true := by
  decide +kernel
def t108555 : CertTree := (.advance 4 6 t147834)
theorem t108555_ok : checkTreeNode 11 72 10 [2,0,6,0,1,9,0,5,3,4] [] [] t108555 = true := by
  dsimp only [t108555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147834_ok]
  decide +kernel
def t108554 : CertTree := (.dual 4 [(1,p 0x4cd18c50a1082),(1,p 0x3cd18c50a1082)] [])
theorem t108554_ok : checkTreeNode 11 72 10 [2,0,6,9,1,0,0,5,3,4] [] [] t108554 = true := by
  decide +kernel
def t108553 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t108553_ok : checkTreeNode 11 72 10 [2,9,6,0,1,0,0,5,3,4] [] [] t108553 = true := by
  decide +kernel
def t108552 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t108552_ok : checkTreeNode 11 72 10 [2,0,6,0,1,0,0,5,3,4] [9] [] t108552 = true := by
  decide +kernel
def t108551 : CertTree := (.branch false t147830 [(1,t147831),(3,t147832),(7,t147833)])
theorem t108551_ok : checkTreeNode 11 72 10 [2,0,6,0,1,8,5,0,3,4] [] [] t108551 = true := by
  dsimp only [t108551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147830_ok,t147831_ok,t147832_ok,t147833_ok]
  decide +kernel
def t108550 : CertTree := (.branch false t147826 [(1,t147827),(5,t147828),(7,t147829)])
theorem t108550_ok : checkTreeNode 11 72 10 [2,0,6,8,1,0,5,0,3,4] [] [] t108550 = true := by
  dsimp only [t108550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147826_ok,t147827_ok,t147828_ok,t147829_ok]
  decide +kernel
def t108549 : CertTree := (.conflictDup 0 3 7 10)
theorem t108549_ok : checkTreeNode 11 72 10 [2,8,6,0,1,0,5,9,3,4] [] [] t108549 = true := by
  decide +kernel
def t108548 : CertTree := (.conflictDup 1 3 5 7)
theorem t108548_ok : checkTreeNode 11 72 10 [2,8,6,0,1,9,5,0,3,4] [] [] t108548 = true := by
  decide +kernel
def t108547 : CertTree := (.conflictDup 0 2 3 5)
theorem t108547_ok : checkTreeNode 11 72 10 [2,8,6,9,1,0,5,0,3,4] [] [] t108547 = true := by
  decide +kernel
def t108546 : CertTree := (.dual 20 [(1,p 0x2a520e54831478c41852082902),(1,p 0x2a520e44731468a41842082102),(1,p 0x52103c63142908)] [])
theorem t108546_ok : checkTreeNode 11 72 10 [2,8,6,0,1,0,5,0,3,4] [9] [] t108546 = true := by
  decide +kernel
def t108545 : CertTree := (.branch false t147822 [(2,t147823),(3,t147824),(5,t147825)])
theorem t108545_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,5,9,3,4] [] [] t108545 = true := by
  dsimp only [t108545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147822_ok,t147823_ok,t147824_ok,t147825_ok]
  decide +kernel
def t108544 : CertTree := (.advance 4 6 t147821)
theorem t108544_ok : checkTreeNode 11 72 10 [2,6,0,0,1,9,5,0,3,4] [] [] t108544 = true := by
  dsimp only [t108544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147821_ok]
  decide +kernel
def t108543 : CertTree := (.advance 3 5 t147820)
theorem t108543_ok : checkTreeNode 11 72 10 [2,6,0,9,1,0,5,0,3,4] [] [] t108543 = true := by
  dsimp only [t108543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147820_ok]
  decide +kernel
def t108542 : CertTree := (.branch false t147816 [(3,t147817),(5,t147818),(7,t147819)])
theorem t108542_ok : checkTreeNode 11 72 10 [2,6,9,0,1,0,5,0,3,4] [] [] t108542 = true := by
  dsimp only [t108542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147816_ok,t147817_ok,t147818_ok,t147819_ok]
  decide +kernel
def t108541 : CertTree := (.dual 49 [(3,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(1,p 0x54941c78e628b1c318818c2)] [])
theorem t108541_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,5,0,3,4] [9] [] t108541 = true := by
  decide +kernel
def t108540 : CertTree := (.conflictDup 4 7 7 10)
theorem t108540_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,9,8,3,4] [] [] t108540 = true := by
  decide +kernel
def t108539 : CertTree := (.conflictDup 3 6 7 10)
theorem t108539_ok : checkTreeNode 11 72 10 [2,0,0,9,1,5,0,8,3,4] [] [] t108539 = true := by
  decide +kernel
def t108538 : CertTree := (.branch false t147812 [(1,t147813),(3,t147814),(6,t147815)])
theorem t108538_ok : checkTreeNode 11 72 10 [2,0,9,0,1,5,0,8,3,4] [] [] t108538 = true := by
  dsimp only [t108538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147812_ok,t147813_ok,t147814_ok,t147815_ok]
  decide +kernel
def t108537 : CertTree := (.conflictDup 0 2 7 9)
theorem t108537_ok : checkTreeNode 11 72 10 [2,9,0,0,1,5,0,8,3,4] [] [] t108537 = true := by
  decide +kernel
def t108536 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t108536_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,0,8,3,4] [9] [] t108536 = true := by
  decide +kernel
def t108535 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t108535_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,8,9,3,4] [] [] t108535 = true := by
  decide +kernel
def t108534 : CertTree := (.dual 16 [(1,p 0x2a520e290614828a41079e3082),(1,p 0x842048a1082)] [])
theorem t108534_ok : checkTreeNode 11 72 10 [2,0,0,9,1,5,8,0,3,4] [] [] t108534 = true := by
  decide +kernel
def t108533 : CertTree := (.branch false t147808 [(1,t147809),(3,t147810),(7,t147811)])
theorem t108533_ok : checkTreeNode 11 72 10 [2,0,9,0,1,5,8,0,3,4] [] [] t108533 = true := by
  dsimp only [t108533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147808_ok,t147809_ok,t147810_ok,t147811_ok]
  decide +kernel
def t108532 : CertTree := (.branch false t147804 [(2,t147805),(3,t147806),(7,t147807)])
theorem t108532_ok : checkTreeNode 11 72 10 [2,9,0,0,1,5,8,0,3,4] [] [] t108532 = true := by
  dsimp only [t108532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147804_ok,t147805_ok,t147806_ok,t147807_ok]
  decide +kernel
def t108531 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t108531_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,8,0,3,4] [9] [] t108531 = true := by
  decide +kernel
def t108530 : CertTree := (.branch false t147799 [(1,t147800),(2,t147801),(6,t147802),(7,t147803)])
theorem t108530_ok : checkTreeNode 11 72 10 [2,0,0,8,1,5,0,0,3,4] [] [] t108530 = true := by
  dsimp only [t108530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147799_ok,t147800_ok,t147801_ok,t147802_ok,t147803_ok]
  decide +kernel
def t108529 : CertTree := (.branch false t147795 [(1,t147796),(3,t147797),(6,t147798)])
theorem t108529_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,0,9,3,4] [] [] t108529 = true := by
  dsimp only [t108529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147795_ok,t147796_ok,t147797_ok,t147798_ok]
  decide +kernel
def t108528 : CertTree := (.branch false t147791 [(1,t147792),(3,t147793),(7,t147794)])
theorem t108528_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,9,0,3,4] [] [] t108528 = true := by
  dsimp only [t108528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147791_ok,t147792_ok,t147793_ok,t147794_ok]
  decide +kernel
def t108527 : CertTree := (.dual 9998 [(333,p 0x2aa94730a39441c81ce31a3082),(1667,p 0xa9e39cc1ce50e1882)] [])
theorem t108527_ok : checkTreeNode 11 72 10 [2,0,8,9,1,5,0,0,3,4] [] [] t108527 = true := by
  decide +kernel
def t108526 : CertTree := (.branch false t147787 [(3,t147788),(6,t147789),(7,t147790)])
theorem t108526_ok : checkTreeNode 11 72 10 [2,9,8,0,1,5,0,0,3,4] [] [] t108526 = true := by
  dsimp only [t108526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147787_ok,t147788_ok,t147789_ok,t147790_ok]
  decide +kernel
def t108525 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t108525_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,0,0,3,4] [9] [] t108525 = true := by
  decide +kernel
def t108524 : CertTree := (.advance 0 2 t147786)
theorem t108524_ok : checkTreeNode 11 72 10 [2,8,0,0,1,5,0,9,3,4] [] [] t108524 = true := by
  dsimp only [t108524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147786_ok]
  decide +kernel
def t108523 : CertTree := (.advance 0 2 t147785)
theorem t108523_ok : checkTreeNode 11 72 10 [2,8,0,0,1,5,9,0,3,4] [] [] t108523 = true := by
  dsimp only [t108523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147785_ok]
  decide +kernel
def t108522 : CertTree := (.conflictDup 0 2 3 5)
theorem t108522_ok : checkTreeNode 11 72 10 [2,8,0,9,1,5,0,0,3,4] [] [] t108522 = true := by
  decide +kernel
def t108521 : CertTree := (.advance 0 2 t147784)
theorem t108521_ok : checkTreeNode 11 72 10 [2,8,9,0,1,5,0,0,3,4] [] [] t108521 = true := by
  dsimp only [t108521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147784_ok]
  decide +kernel
def t108520 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t108520_ok : checkTreeNode 11 72 10 [2,8,0,0,1,5,0,0,3,4] [9] [] t108520 = true := by
  decide +kernel
def t69077 : CertTree := (.advance 1 3 t108560)
theorem t69077_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,0,8,7,3] [] [] t69077 = true := by
  dsimp only [t69077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108560_ok]
  decide +kernel
def t69076 : CertTree := (.advance 1 3 t108559)
theorem t69076_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,8,0,7,3] [] [] t69076 = true := by
  dsimp only [t69076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108559_ok]
  decide +kernel
def t69075 : CertTree := (.conflictDup 1 3 4 6)
theorem t69075_ok : checkTreeNode 11 72 9 [2,4,5,0,1,8,0,0,7,3] [] [] t69075 = true := by
  decide +kernel
def t69074 : CertTree := (.conflictDup 1 3 3 5)
theorem t69074_ok : checkTreeNode 11 72 9 [2,4,5,8,1,0,0,0,7,3] [] [] t69074 = true := by
  decide +kernel
def t69073 : CertTree := (.dual 10003 [(1429,p 0x5513c731458a41852082102),(4285,p 0x89e318c)] [])
theorem t69073_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,0,0,7,3] [8] [] t69073 = true := by
  decide +kernel
def t69072 : CertTree := (.conflictDup 0 3 8 10)
theorem t69072_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,0,7,8,3] [] [] t69072 = true := by
  decide +kernel
def t69071 : CertTree := (.advance 1 3 t108558)
theorem t69071_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,8,7,0,3] [] [] t69071 = true := by
  dsimp only [t69071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108558_ok]
  decide +kernel
def t69070 : CertTree := (.conflictDup 1 3 4 6)
theorem t69070_ok : checkTreeNode 11 72 9 [2,4,5,0,1,8,0,7,0,3] [] [] t69070 = true := by
  decide +kernel
def t69069 : CertTree := (.conflictDup 1 3 3 5)
theorem t69069_ok : checkTreeNode 11 72 9 [2,4,5,8,1,0,0,7,0,3] [] [] t69069 = true := by
  decide +kernel
def t69068 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69068_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,0,7,0,3] [8] [] t69068 = true := by
  decide +kernel
def t69067 : CertTree := (.conflictDup 0 3 8 10)
theorem t69067_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,7,0,8,3] [] [] t69067 = true := by
  decide +kernel
def t69066 : CertTree := (.advance 1 3 t108557)
theorem t69066_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,7,8,0,3] [] [] t69066 = true := by
  dsimp only [t69066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108557_ok]
  decide +kernel
def t69065 : CertTree := (.conflictDup 1 3 4 6)
theorem t69065_ok : checkTreeNode 11 72 9 [2,4,5,0,1,8,7,0,0,3] [] [] t69065 = true := by
  decide +kernel
def t69064 : CertTree := (.conflictDup 1 3 3 5)
theorem t69064_ok : checkTreeNode 11 72 9 [2,4,5,8,1,0,7,0,0,3] [] [] t69064 = true := by
  decide +kernel
def t69063 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t69063_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,7,0,0,3] [8] [] t69063 = true := by
  decide +kernel
def t69062 : CertTree := (.branch false t108552 [(1,t108553),(3,t108554),(5,t108555),(6,t108556)])
theorem t69062_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,0,5,3,4] [] [] t69062 = true := by
  dsimp only [t69062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108552_ok,t108553_ok,t108554_ok,t108555_ok,t108556_ok]
  decide +kernel
def t69061 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69061_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,5,8,3,4] [] [] t69061 = true := by
  decide +kernel
def t69060 : CertTree := (.advance 4 6 t108551)
theorem t69060_ok : checkTreeNode 11 72 9 [2,0,6,0,1,8,5,0,3,4] [] [] t69060 = true := by
  dsimp only [t69060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108551_ok]
  decide +kernel
def t69059 : CertTree := (.advance 3 5 t108550)
theorem t69059_ok : checkTreeNode 11 72 9 [2,0,6,8,1,0,5,0,3,4] [] [] t69059 = true := by
  dsimp only [t69059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108550_ok]
  decide +kernel
def t69058 : CertTree := (.branch false t108546 [(3,t108547),(5,t108548),(7,t108549)])
theorem t69058_ok : checkTreeNode 11 72 9 [2,8,6,0,1,0,5,0,3,4] [] [] t69058 = true := by
  dsimp only [t69058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108546_ok,t108547_ok,t108548_ok,t108549_ok]
  decide +kernel
def t69057 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69057_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,5,0,3,4] [8] [] t69057 = true := by
  decide +kernel
def t69056 : CertTree := (.branch false t108541 [(2,t108542),(3,t108543),(5,t108544),(7,t108545)])
theorem t69056_ok : checkTreeNode 11 72 9 [2,6,0,0,1,0,5,0,3,4] [] [] t69056 = true := by
  dsimp only [t69056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108541_ok,t108542_ok,t108543_ok,t108544_ok,t108545_ok]
  decide +kernel
def t69055 : CertTree := (.branch false t108536 [(1,t108537),(2,t108538),(3,t108539),(6,t108540)])
theorem t69055_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,0,8,3,4] [] [] t69055 = true := by
  dsimp only [t69055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108536_ok,t108537_ok,t108538_ok,t108539_ok,t108540_ok]
  decide +kernel
def t69054 : CertTree := (.branch false t108531 [(1,t108532),(2,t108533),(3,t108534),(7,t108535)])
theorem t69054_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,8,0,3,4] [] [] t69054 = true := by
  dsimp only [t69054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108531_ok,t108532_ok,t108533_ok,t108534_ok,t108535_ok]
  decide +kernel
def t69053 : CertTree := (.advance 3 5 t108530)
theorem t69053_ok : checkTreeNode 11 72 9 [2,0,0,8,1,5,0,0,3,4] [] [] t69053 = true := by
  dsimp only [t69053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108530_ok]
  decide +kernel
def t69052 : CertTree := (.branch false t108525 [(1,t108526),(3,t108527),(6,t108528),(7,t108529)])
theorem t69052_ok : checkTreeNode 11 72 9 [2,0,8,0,1,5,0,0,3,4] [] [] t69052 = true := by
  dsimp only [t69052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108525_ok,t108526_ok,t108527_ok,t108528_ok,t108529_ok]
  decide +kernel
def t69051 : CertTree := (.branch false t108520 [(2,t108521),(3,t108522),(6,t108523),(7,t108524)])
theorem t69051_ok : checkTreeNode 11 72 9 [2,8,0,0,1,5,0,0,3,4] [] [] t69051 = true := by
  dsimp only [t69051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108520_ok,t108521_ok,t108522_ok,t108523_ok,t108524_ok]
  decide +kernel
def t69050 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t69050_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,0,0,3,4] [8] [] t69050 = true := by
  decide +kernel
def t37381 : CertTree := (.branch false t69073 [(3,t69074),(5,t69075),(6,t69076),(7,t69077)])
theorem t37381_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,0,0,7,3] [] [] t37381 = true := by
  dsimp only [t37381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69073_ok,t69074_ok,t69075_ok,t69076_ok,t69077_ok]
  decide +kernel
def t37380 : CertTree := (.branch false t69068 [(3,t69069),(5,t69070),(6,t69071),(8,t69072)])
theorem t37380_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,0,7,0,3] [] [] t37380 = true := by
  dsimp only [t37380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69068_ok,t69069_ok,t69070_ok,t69071_ok,t69072_ok]
  decide +kernel
def t37379 : CertTree := (.branch false t69063 [(3,t69064),(5,t69065),(7,t69066),(8,t69067)])
theorem t37379_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,7,0,0,3] [] [] t37379 = true := by
  dsimp only [t37379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69063_ok,t69064_ok,t69065_ok,t69066_ok,t69067_ok]
  decide +kernel
def t37378 : CertTree := (.dual 10003 [(667,p 0xaaa890730839468c41862082902),(1333,p 0x1544739c2908),(4667,p 0x9a239ce)] [])
theorem t37378_ok : checkTreeNode 11 72 8 [2,4,5,0,1,7,0,0,0,3] [] [] t37378 = true := by
  decide +kernel
def t37377 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t37377_ok : checkTreeNode 11 72 8 [2,4,5,7,1,0,0,0,0,3] [] [] t37377 = true := by
  decide +kernel
def t37376 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37376_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,0,0,0,3] [7] [] t37376 = true := by
  decide +kernel
def t37375 : CertTree := (.advance 7 9 t69062)
theorem t37375_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,0,5,3,4] [] [] t37375 = true := by
  dsimp only [t37375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69062_ok]
  decide +kernel
def t37374 : CertTree := (.branch false t69057 [(1,t69058),(3,t69059),(5,t69060),(7,t69061)])
theorem t37374_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,5,0,3,4] [] [] t37374 = true := by
  dsimp only [t37374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69057_ok,t69058_ok,t69059_ok,t69060_ok,t69061_ok]
  decide +kernel
def t37373 : CertTree := (.advance 0 2 t69056)
theorem t37373_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,5,0,3,4] [] [] t37373 = true := by
  dsimp only [t37373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69056_ok]
  decide +kernel
def t37372 : CertTree := (.branch false t69050 [(1,t69051),(2,t69052),(3,t69053),(6,t69054),(7,t69055)])
theorem t37372_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,0,0,3,4] [] [] t37372 = true := by
  dsimp only [t37372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69050_ok,t69051_ok,t69052_ok,t69053_ok,t69054_ok,t69055_ok]
  decide +kernel
def t17527 : CertTree := (.branch false t37376 [(3,t37377),(5,t37378),(6,t37379),(7,t37380),(8,t37381)])
theorem t17527_ok : checkTreeNode 11 72 7 [2,4,5,0,1,0,0,0,0,3] [] [] t17527 = true := by
  dsimp only [t17527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37376_ok,t37377_ok,t37378_ok,t37379_ok,t37380_ok,t37381_ok]
  decide +kernel
def t17526 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17526_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,6,5,3,4] [] [] t17526 = true := by
  decide +kernel
def t17525 : CertTree := (.conflictDup 4 6 8 10)
theorem t17525_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,0,5,3,4] [] [] t17525 = true := by
  decide +kernel
def t17524 : CertTree := (.conflictDup 3 5 8 10)
theorem t17524_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,0,5,3,4] [] [] t17524 = true := by
  decide +kernel
def t17523 : CertTree := (.advance 8 10 t37375)
theorem t17523_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,0,5,3,4] [] [] t17523 = true := by
  dsimp only [t17523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37375_ok]
  decide +kernel
def t17522 : CertTree := (.conflictDup 0 2 7 9)
theorem t17522_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,0,5,3,4] [] [] t17522 = true := by
  decide +kernel
def t17521 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17521_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,0,5,3,4] [6] [] t17521 = true := by
  decide +kernel
def t17520 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17520_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,6,3,4] [] [] t17520 = true := by
  decide +kernel
def t17519 : CertTree := (.conflictDup 4 6 8 10)
theorem t17519_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,5,0,3,4] [] [] t17519 = true := by
  decide +kernel
def t17518 : CertTree := (.conflictDup 3 5 8 10)
theorem t17518_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,5,0,3,4] [] [] t17518 = true := by
  decide +kernel
def t17517 : CertTree := (.advance 8 10 t37374)
theorem t17517_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,5,0,3,4] [] [] t17517 = true := by
  dsimp only [t17517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37374_ok]
  decide +kernel
def t17516 : CertTree := (.advance 8 10 t37373)
theorem t17516_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,5,0,3,4] [] [] t17516 = true := by
  dsimp only [t17516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37373_ok]
  decide +kernel
def t17515 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t17515_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,0,3,4] [6] [] t17515 = true := by
  decide +kernel
def t17514 : CertTree := (.advance 8 10 t37372)
theorem t17514_ok : checkTreeNode 11 72 7 [2,0,0,0,1,5,0,0,3,4] [] [] t17514 = true := by
  dsimp only [t17514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37372_ok]
  decide +kernel
def t6220 : CertTree := (.conflictDup 0 2 4 6)
theorem t6220_ok : checkTreeNode 11 72 6 [2,4,0,0,1,5,0,0,0,3] [] [] t6220 = true := by
  decide +kernel
def t6219 : CertTree := (.conflictDup 0 2 3 5)
theorem t6219_ok : checkTreeNode 11 72 6 [2,4,0,5,1,0,0,0,0,3] [] [] t6219 = true := by
  decide +kernel
def t6218 : CertTree := (.advance 0 2 t17527)
theorem t6218_ok : checkTreeNode 11 72 6 [2,4,5,0,1,0,0,0,0,3] [] [] t6218 = true := by
  dsimp only [t6218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17527_ok]
  decide +kernel
def t6217 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t6217_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,0,0,3] [5] [] t6217 = true := by
  decide +kernel
def t6216 : CertTree := (.branch false t17521 [(1,t17522),(2,t17523),(3,t17524),(5,t17525),(6,t17526)])
theorem t6216_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,5,3,4] [] [] t6216 = true := by
  dsimp only [t6216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17521_ok,t17522_ok,t17523_ok,t17524_ok,t17525_ok,t17526_ok]
  decide +kernel
def t6215 : CertTree := (.branch false t17515 [(1,t17516),(2,t17517),(3,t17518),(5,t17519),(7,t17520)])
theorem t6215_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,5,0,3,4] [] [] t6215 = true := by
  dsimp only [t6215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17515_ok,t17516_ok,t17517_ok,t17518_ok,t17519_ok,t17520_ok]
  decide +kernel
def t6214 : CertTree := (.advance 4 6 t17514)
theorem t6214_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,0,0,3,4] [] [] t6214 = true := by
  dsimp only [t6214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17514_ok]
  decide +kernel
end Pure11L72
