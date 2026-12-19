import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226440 : CertTree := (.conflictDup 0 3 6 9)
theorem t226440_ok : checkTreeNode 11 72 16 [1,12,8,14,3,7,15,2,4,5] [] [] t226440 = true := by
  decide +kernel
def t226439 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226439_ok : checkTreeNode 11 72 16 [1,12,8,14,3,7,0,2,4,5] [15] [] t226439 = true := by
  decide +kernel
def t221651 : CertTree := (.conflictDup 1 3 6 9)
theorem t221651_ok : checkTreeNode 11 72 15 [1,12,8,0,3,7,14,2,4,5] [] [] t221651 = true := by
  decide +kernel
def t221650 : CertTree := (.branch false t226439 [(6,t226440)])
theorem t221650_ok : checkTreeNode 11 72 15 [1,12,8,14,3,7,0,2,4,5] [] [] t221650 = true := by
  dsimp only [t221650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226439_ok,t226440_ok]
  decide +kernel
def t221649 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t221649_ok : checkTreeNode 11 72 15 [1,12,8,0,3,7,0,2,4,5] [14] [] t221649 = true := by
  decide +kernel
def t210619 : CertTree := (.conflictDup 3 5 6 8)
theorem t210619_ok : checkTreeNode 11 72 14 [1,0,8,12,3,7,13,2,4,5] [] [] t210619 = true := by
  decide +kernel
def t210618 : CertTree := (.conflictDup 0 3 3 6)
theorem t210618_ok : checkTreeNode 11 72 14 [1,13,8,12,3,7,0,2,4,5] [] [] t210618 = true := by
  decide +kernel
def t210617 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210617_ok : checkTreeNode 11 72 14 [1,0,8,12,3,7,0,2,4,5] [13] [] t210617 = true := by
  decide +kernel
def t210616 : CertTree := (.branch false t221649 [(3,t221650),(6,t221651)])
theorem t210616_ok : checkTreeNode 11 72 14 [1,12,8,0,3,7,0,2,4,5] [] [] t210616 = true := by
  dsimp only [t210616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221649_ok,t221650_ok,t221651_ok]
  decide +kernel
def t189225 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t189225_ok : checkTreeNode 11 72 13 [1,0,8,0,3,7,12,2,4,5] [] [] t189225 = true := by
  decide +kernel
def t189224 : CertTree := (.branch false t210617 [(1,t210618),(6,t210619)])
theorem t189224_ok : checkTreeNode 11 72 13 [1,0,8,12,3,7,0,2,4,5] [] [] t189224 = true := by
  dsimp only [t189224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210617_ok,t210618_ok,t210619_ok]
  decide +kernel
def t189223 : CertTree := (.advance 0 2 t210616)
theorem t189223_ok : checkTreeNode 11 72 13 [1,12,8,0,3,7,0,2,4,5] [] [] t189223 = true := by
  dsimp only [t189223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210616_ok]
  decide +kernel
def t189222 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t189222_ok : checkTreeNode 11 72 13 [1,0,8,0,3,7,0,2,4,5] [12] [] t189222 = true := by
  decide +kernel
def t159021 : CertTree := (.branch false t189222 [(1,t189223),(3,t189224),(6,t189225)])
theorem t159021_ok : checkTreeNode 11 72 12 [1,0,8,0,3,7,0,2,4,5] [] [] t159021 = true := by
  dsimp only [t159021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189222_ok,t189223_ok,t189224_ok,t189225_ok]
  decide +kernel
def t122382 : CertTree := (.advance 7 10 t159021)
theorem t122382_ok : checkTreeNode 11 72 11 [1,0,8,0,3,7,0,2,4,5] [] [] t122382 = true := by
  dsimp only [t122382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159021_ok]
  decide +kernel
def t122381 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122381_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,10,2,4,7] [] [] t122381 = true := by
  decide +kernel
def t122380 : CertTree := (.conflictDup 3 5 7 10)
theorem t122380_ok : checkTreeNode 11 72 11 [1,0,9,10,3,5,0,2,4,7] [] [] t122380 = true := by
  decide +kernel
def t122379 : CertTree := (.conflictDup 0 2 8 10)
theorem t122379_ok : checkTreeNode 11 72 11 [1,10,9,0,3,5,0,2,4,7] [] [] t122379 = true := by
  decide +kernel
def t122378 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122378_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,0,2,4,7] [10] [] t122378 = true := by
  decide +kernel
def t83705 : CertTree := (.advance 4 6 t122382)
theorem t83705_ok : checkTreeNode 11 72 10 [1,0,8,0,3,7,0,2,4,5] [] [] t83705 = true := by
  dsimp only [t83705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122382_ok]
  decide +kernel
def t83704 : CertTree := (.conflictDup 6 8 8 10)
theorem t83704_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,9,2,4,7] [] [] t83704 = true := by
  decide +kernel
def t83703 : CertTree := (.dual 9998 [(714,p 0x1528e614728839069a3082),(1429,p 0x38a1082)] [])
theorem t83703_ok : checkTreeNode 11 72 10 [1,0,0,9,3,5,0,2,4,7] [] [] t83703 = true := by
  decide +kernel
def t83702 : CertTree := (.branch false t122378 [(1,t122379),(3,t122380),(6,t122381)])
theorem t83702_ok : checkTreeNode 11 72 10 [1,0,9,0,3,5,0,2,4,7] [] [] t83702 = true := by
  dsimp only [t83702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122378_ok,t122379_ok,t122380_ok,t122381_ok]
  decide +kernel
def t83701 : CertTree := (.dual 10 [(1,p 0x1524e612728d2c318818c2),(5,p 0x1218c6)] [])
theorem t83701_ok : checkTreeNode 11 72 10 [1,9,0,0,3,5,0,2,4,7] [] [] t83701 = true := by
  decide +kernel
def t83700 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t83700_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,0,2,4,7] [9] [] t83700 = true := by
  decide +kernel
def t83699 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t83699_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,9,2,4,8] [] [] t83699 = true := by
  decide +kernel
def t83698 : CertTree := (.conflictDup 3 5 8 10)
theorem t83698_ok : checkTreeNode 11 72 10 [1,0,5,9,3,7,0,2,4,8] [] [] t83698 = true := by
  decide +kernel
def t83697 : CertTree := (.conflictDup 1 3 7 10)
theorem t83697_ok : checkTreeNode 11 72 10 [1,9,5,0,3,7,0,2,4,8] [] [] t83697 = true := by
  decide +kernel
def t83696 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83696_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,0,2,4,8] [9] [] t83696 = true := by
  decide +kernel
def t49645 : CertTree := (.conflictDup 4 6 6 8)
theorem t49645_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,8,2,4,5] [] [] t49645 = true := by
  decide +kernel
def t49644 : CertTree := (.conflictDup 3 5 7 10)
theorem t49644_ok : checkTreeNode 11 72 9 [1,0,0,8,3,7,0,2,4,5] [] [] t49644 = true := by
  decide +kernel
def t49643 : CertTree := (.advance 8 10 t83705)
theorem t49643_ok : checkTreeNode 11 72 9 [1,0,8,0,3,7,0,2,4,5] [] [] t49643 = true := by
  dsimp only [t49643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83705_ok]
  decide +kernel
def t49642 : CertTree := (.conflictDup 0 2 8 10)
theorem t49642_ok : checkTreeNode 11 72 9 [1,8,0,0,3,7,0,2,4,5] [] [] t49642 = true := by
  decide +kernel
def t49641 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t49641_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,0,2,4,5] [8] [] t49641 = true := by
  decide +kernel
def t49640 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t49640_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,8,2,4,5] [] [] t49640 = true := by
  decide +kernel
def t49639 : CertTree := (.conflictDup 4 6 7 10)
theorem t49639_ok : checkTreeNode 11 72 9 [1,0,7,0,3,8,0,2,4,5] [] [] t49639 = true := by
  decide +kernel
def t49638 : CertTree := (.conflictDup 3 5 7 10)
theorem t49638_ok : checkTreeNode 11 72 9 [1,0,7,8,3,0,0,2,4,5] [] [] t49638 = true := by
  decide +kernel
def t49637 : CertTree := (.conflictDup 0 2 8 10)
theorem t49637_ok : checkTreeNode 11 72 9 [1,8,7,0,3,0,0,2,4,5] [] [] t49637 = true := by
  decide +kernel
def t49636 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49636_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,0,2,4,5] [8] [] t49636 = true := by
  decide +kernel
def t49635 : CertTree := (.branch false t83700 [(1,t83701),(2,t83702),(3,t83703),(6,t83704)])
theorem t49635_ok : checkTreeNode 11 72 9 [1,0,0,0,3,5,0,2,4,7] [] [] t49635 = true := by
  dsimp only [t49635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83700_ok,t83701_ok,t83702_ok,t83703_ok,t83704_ok]
  decide +kernel
def t49634 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49634_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,8,2,4,7] [] [] t49634 = true := by
  decide +kernel
def t49633 : CertTree := (.conflictDup 4 6 8 10)
theorem t49633_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,0,2,4,7] [] [] t49633 = true := by
  decide +kernel
def t49632 : CertTree := (.conflictDup 3 5 8 10)
theorem t49632_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,0,2,4,7] [] [] t49632 = true := by
  decide +kernel
def t49631 : CertTree := (.conflictDup 1 3 7 10)
theorem t49631_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,0,2,4,7] [] [] t49631 = true := by
  decide +kernel
def t49630 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49630_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,0,2,4,7] [8] [] t49630 = true := by
  decide +kernel
def t49629 : CertTree := (.branch false t83696 [(1,t83697),(3,t83698),(6,t83699)])
theorem t49629_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,2,4,8] [] [] t49629 = true := by
  dsimp only [t49629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83696_ok,t83697_ok,t83698_ok,t83699_ok]
  decide +kernel
def t49628 : CertTree := (.conflictDup 4 6 6 8)
theorem t49628_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,8,2,4,0] [] [] t49628 = true := by
  decide +kernel
def t49627 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49627_ok : checkTreeNode 11 72 9 [1,0,5,8,3,7,0,2,4,0] [] [] t49627 = true := by
  decide +kernel
def t49626 : CertTree := (.dual 10004 [(455,p 0xa94a48a520a92730939468c41852082902),(2727,p 0x15294914a40839c2908)] [])
theorem t49626_ok : checkTreeNode 11 72 9 [1,8,5,0,3,7,0,2,4,0] [] [] t49626 = true := by
  decide +kernel
def t49625 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49625_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,0,2,4,0] [8] [] t49625 = true := by
  decide +kernel
def t25283 : CertTree := (.conflictDup 6 8 8 10)
theorem t25283_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,7,2,4,5] [] [] t25283 = true := by
  decide +kernel
def t25282 : CertTree := (.branch false t49641 [(1,t49642),(2,t49643),(3,t49644),(6,t49645)])
theorem t25282_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,0,2,4,5] [] [] t25282 = true := by
  dsimp only [t25282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49641_ok,t49642_ok,t49643_ok,t49644_ok,t49645_ok]
  decide +kernel
def t25281 : CertTree := (.dual 10 [(2,p 0x1334631458a1082),(1,p 0x1134631448a1082),(1,p 0x1134631438a1082),(1,p 0x34631438a1082)] [])
theorem t25281_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,0,2,4,5] [] [] t25281 = true := by
  decide +kernel
def t25280 : CertTree := (.branch false t49636 [(1,t49637),(3,t49638),(5,t49639),(6,t49640)])
theorem t25280_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,0,2,4,5] [] [] t25280 = true := by
  dsimp only [t25280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49636_ok,t49637_ok,t49638_ok,t49639_ok,t49640_ok]
  decide +kernel
def t25279 : CertTree := (.dual 8 [(2,p 0x2668c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0xd18c51618c6)] [])
theorem t25279_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,0,2,4,5] [] [] t25279 = true := by
  decide +kernel
def t25278 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25278_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,0,2,4,5] [7] [] t25278 = true := by
  decide +kernel
def t25277 : CertTree := (.advance 4 6 t49635)
theorem t25277_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,2,4,7] [] [] t25277 = true := by
  dsimp only [t25277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49635_ok]
  decide +kernel
def t25276 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t25276_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,7,2,4,0] [] [] t25276 = true := by
  decide +kernel
def t25275 : CertTree := (.dual 10004 [(667,p 0x15294914a41528e612728939069a3082),(666,p 0x15294914a40739c48a1082),(334,p 0xa94a48a52048a1082),(666,p 0x1529490a1082)] [])
theorem t25275_ok : checkTreeNode 11 72 8 [1,0,0,7,3,5,0,2,4,0] [] [] t25275 = true := by
  decide +kernel
def t25274 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d1883162882),(1,p 0x294a0a1082),(5,p 0x5294)] [])
theorem t25274_ok : checkTreeNode 11 72 8 [1,0,7,0,3,5,0,2,4,0] [] [] t25274 = true := by
  decide +kernel
def t25273 : CertTree := (.conflictDup 0 2 4 6)
theorem t25273_ok : checkTreeNode 11 72 8 [1,7,0,0,3,5,0,2,4,0] [] [] t25273 = true := by
  decide +kernel
def t25272 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t25272_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,2,4,0] [7] [] t25272 = true := by
  decide +kernel
def t25271 : CertTree := (.branch false t49630 [(1,t49631),(3,t49632),(5,t49633),(6,t49634)])
theorem t25271_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,2,4,7] [] [] t25271 = true := by
  dsimp only [t25271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49630_ok,t49631_ok,t49632_ok,t49633_ok,t49634_ok]
  decide +kernel
def t25270 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t25270_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,7,2,4,0] [] [] t25270 = true := by
  decide +kernel
def t25269 : CertTree := (.branch false t49625 [(1,t49626),(3,t49627),(6,t49628),(9,t49629)])
theorem t25269_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,0,2,4,0] [] [] t25269 = true := by
  dsimp only [t25269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49625_ok,t49626_ok,t49627_ok,t49628_ok,t49629_ok]
  decide +kernel
def t25268 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t25268_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,0,2,4,0] [] [] t25268 = true := by
  decide +kernel
def t25267 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25267_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,0,2,4,0] [] [] t25267 = true := by
  decide +kernel
def t25266 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t25266_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,0,2,4,0] [7] [] t25266 = true := by
  decide +kernel
def t10219 : CertTree := (.branch false t25278 [(1,t25279),(2,t25280),(3,t25281),(5,t25282),(6,t25283)])
theorem t10219_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,0,2,4,5] [] [] t10219 = true := by
  dsimp only [t10219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25278_ok,t25279_ok,t25280_ok,t25281_ok,t25282_ok,t25283_ok]
  decide +kernel
def t10218 : CertTree := (.branch false t25272 [(1,t25273),(2,t25274),(3,t25275),(6,t25276),(9,t25277)])
theorem t10218_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,2,4,0] [] [] t10218 = true := by
  dsimp only [t10218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25272_ok,t25273_ok,t25274_ok,t25275_ok,t25276_ok,t25277_ok]
  decide +kernel
def t10217 : CertTree := (.branch false t25266 [(1,t25267),(3,t25268),(5,t25269),(6,t25270),(9,t25271)])
theorem t10217_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,0,2,4,0] [] [] t10217 = true := by
  dsimp only [t10217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25266_ok,t25267_ok,t25268_ok,t25269_ok,t25270_ok,t25271_ok]
  decide +kernel
def t3211 : CertTree := (.advance 7 9 t10219)
theorem t3211_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,2,4,5] [] [] t3211 = true := by
  dsimp only [t3211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10219_ok]
  decide +kernel
def t3210 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3210_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,5,2,4,0] [] [] t3210 = true := by
  decide +kernel
def t3209 : CertTree := (.advance 7 9 t10218)
theorem t3209_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,0,2,4,0] [] [] t3209 = true := by
  dsimp only [t3209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10218_ok]
  decide +kernel
def t3208 : CertTree := (.dual 10000 [(357,p 0x2a529229482a99262883106962882),(357,p 0x2a529229482668c628631058e1882),(2322,p 0x15294914a41134631448a1082),(535,p 0x294a0a1082)] [])
theorem t3208_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,0,2,4,0] [] [] t3208 = true := by
  decide +kernel
def t3207 : CertTree := (.advance 7 9 t10217)
theorem t3207_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,0,2,4,0] [] [] t3207 = true := by
  dsimp only [t3207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10217_ok]
  decide +kernel
def t3206 : CertTree := (.conflictDup 0 2 7 9)
theorem t3206_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,0,2,4,0] [] [] t3206 = true := by
  decide +kernel
def t3205 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t3205_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,2,4,0] [5] [] t3205 = true := by
  decide +kernel
def t699 : CertTree := (.branch false t3205 [(1,t3206),(2,t3207),(3,t3208),(5,t3209),(6,t3210),(9,t3211)])
theorem t699_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,0,2,4,0] [] [] t699 = true := by
  dsimp only [t699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3205_ok,t3206_ok,t3207_ok,t3208_ok,t3209_ok,t3210_ok,t3211_ok]
  decide +kernel
end Pure11L72
