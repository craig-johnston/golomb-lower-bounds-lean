import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203313 : CertTree := (.conflictDup 4 7 7 9)
theorem t203313_ok : checkTreeNode 11 72 13 [2,6,1,0,5,12,4,11,10,3] [] [] t203313 = true := by
  decide +kernel
def t203312 : CertTree := (.conflictDup 2 4 8 10)
theorem t203312_ok : checkTreeNode 11 72 13 [2,6,1,12,5,0,4,11,10,3] [] [] t203312 = true := by
  decide +kernel
def t203311 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203311_ok : checkTreeNode 11 72 13 [2,6,1,0,5,0,4,11,10,3] [12] [] t203311 = true := by
  decide +kernel
def t203310 : CertTree := (.conflictDup 4 6 6 8)
theorem t203310_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,4,12,10,3] [] [] t203310 = true := by
  decide +kernel
def t203309 : CertTree := (.conflictDup 2 4 8 10)
theorem t203309_ok : checkTreeNode 11 72 13 [2,6,1,12,5,11,4,0,10,3] [] [] t203309 = true := by
  decide +kernel
def t203308 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t203308_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,4,0,10,3] [12] [] t203308 = true := by
  decide +kernel
def t203307 : CertTree := (.conflictDup 5 7 8 10)
theorem t203307_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,4,10,12,3] [] [] t203307 = true := by
  decide +kernel
def t203306 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t203306_ok : checkTreeNode 11 72 13 [2,6,1,12,5,11,4,10,0,3] [] [] t203306 = true := by
  decide +kernel
def t203305 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203305_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,4,10,0,3] [12] [] t203305 = true := by
  decide +kernel
def t177230 : CertTree := (.conflictDup 4 6 7 9)
theorem t177230_ok : checkTreeNode 11 72 12 [2,0,1,7,5,11,4,10,6,3] [] [] t177230 = true := by
  decide +kernel
def t177229 : CertTree := (.conflictDup 1 4 7 10)
theorem t177229_ok : checkTreeNode 11 72 12 [2,11,1,7,5,0,4,10,6,3] [] [] t177229 = true := by
  decide +kernel
def t177228 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t177228_ok : checkTreeNode 11 72 12 [2,0,1,7,5,0,4,10,6,3] [11] [] t177228 = true := by
  decide +kernel
def t177227 : CertTree := (.branch false t203311 [(3,t203312),(5,t203313)])
theorem t177227_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,4,11,10,3] [] [] t177227 = true := by
  dsimp only [t177227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203311_ok,t203312_ok,t203313_ok]
  decide +kernel
def t177226 : CertTree := (.branch false t203308 [(3,t203309),(7,t203310)])
theorem t177226_ok : checkTreeNode 11 72 12 [2,6,1,0,5,11,4,0,10,3] [] [] t177226 = true := by
  dsimp only [t177226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203308_ok,t203309_ok,t203310_ok]
  decide +kernel
def t177225 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t177225_ok : checkTreeNode 11 72 12 [2,6,1,11,5,0,4,0,10,3] [] [] t177225 = true := by
  decide +kernel
def t177224 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t177224_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,4,0,10,3] [11] [] t177224 = true := by
  decide +kernel
def t177223 : CertTree := (.conflictDup 6 8 8 10)
theorem t177223_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,4,10,11,3] [] [] t177223 = true := by
  decide +kernel
def t177222 : CertTree := (.branch false t203305 [(3,t203306),(8,t203307)])
theorem t177222_ok : checkTreeNode 11 72 12 [2,6,1,0,5,11,4,10,0,3] [] [] t177222 = true := by
  dsimp only [t177222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203305_ok,t203306_ok,t203307_ok]
  decide +kernel
def t177221 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177221_ok : checkTreeNode 11 72 12 [2,6,1,11,5,0,4,10,0,3] [] [] t177221 = true := by
  decide +kernel
def t177220 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177220_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,4,10,0,3] [11] [] t177220 = true := by
  decide +kernel
def t177219 : CertTree := (.conflictDup 5 7 8 10)
theorem t177219_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,4,0,11,3] [] [] t177219 = true := by
  decide +kernel
def t177218 : CertTree := (.conflictDup 4 6 6 8)
theorem t177218_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,4,11,0,3] [] [] t177218 = true := by
  decide +kernel
def t177217 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t177217_ok : checkTreeNode 11 72 12 [2,6,1,11,5,10,4,0,0,3] [] [] t177217 = true := by
  decide +kernel
def t177216 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t177216_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,4,0,0,3] [11] [] t177216 = true := by
  decide +kernel
def t142830 : CertTree := (.conflictDup 5 7 7 9)
theorem t142830_ok : checkTreeNode 11 72 11 [2,0,1,6,0,10,4,9,5,3] [] [] t142830 = true := by
  decide +kernel
def t142829 : CertTree := (.conflictDup 2 5 7 10)
theorem t142829_ok : checkTreeNode 11 72 11 [2,0,1,6,10,0,4,9,5,3] [] [] t142829 = true := by
  decide +kernel
def t142828 : CertTree := (.conflictDup 1 4 7 10)
theorem t142828_ok : checkTreeNode 11 72 11 [2,10,1,6,0,0,4,9,5,3] [] [] t142828 = true := by
  decide +kernel
def t142827 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t142827_ok : checkTreeNode 11 72 11 [2,0,1,6,0,0,4,9,5,3] [10] [] t142827 = true := by
  decide +kernel
def t142826 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t142826_ok : checkTreeNode 11 72 11 [2,0,1,6,0,9,4,10,5,3] [] [] t142826 = true := by
  decide +kernel
def t142825 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142825_ok : checkTreeNode 11 72 11 [2,0,1,6,10,9,4,0,5,3] [] [] t142825 = true := by
  decide +kernel
def t142824 : CertTree := (.conflictDup 0 3 5 7)
theorem t142824_ok : checkTreeNode 11 72 11 [2,10,1,6,0,9,4,0,5,3] [] [] t142824 = true := by
  decide +kernel
def t142823 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142823_ok : checkTreeNode 11 72 11 [2,0,1,6,0,9,4,0,5,3] [10] [] t142823 = true := by
  decide +kernel
def t142822 : CertTree := (.conflictDup 3 5 7 9)
theorem t142822_ok : checkTreeNode 11 72 11 [2,0,1,6,9,0,4,10,5,3] [] [] t142822 = true := by
  decide +kernel
def t142821 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142821_ok : checkTreeNode 11 72 11 [2,0,1,6,9,10,4,0,5,3] [] [] t142821 = true := by
  decide +kernel
def t142820 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142820_ok : checkTreeNode 11 72 11 [2,10,1,6,9,0,4,0,5,3] [] [] t142820 = true := by
  decide +kernel
def t142819 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142819_ok : checkTreeNode 11 72 11 [2,0,1,6,9,0,4,0,5,3] [10] [] t142819 = true := by
  decide +kernel
def t142818 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t142818_ok : checkTreeNode 11 72 11 [2,0,1,6,0,5,4,10,8,3] [] [] t142818 = true := by
  decide +kernel
def t142817 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t142817_ok : checkTreeNode 11 72 11 [2,0,1,6,10,5,4,0,8,3] [] [] t142817 = true := by
  decide +kernel
def t142816 : CertTree := (.conflictDup 1 3 8 10)
theorem t142816_ok : checkTreeNode 11 72 11 [2,10,1,6,0,5,4,0,8,3] [] [] t142816 = true := by
  decide +kernel
def t142815 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142815_ok : checkTreeNode 11 72 11 [2,0,1,6,0,5,4,0,8,3] [10] [] t142815 = true := by
  decide +kernel
def t142814 : CertTree := (.branch false t177228 [(1,t177229),(5,t177230)])
theorem t142814_ok : checkTreeNode 11 72 11 [2,0,1,7,5,0,4,10,6,3] [] [] t142814 = true := by
  dsimp only [t142814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177228_ok,t177229_ok,t177230_ok]
  decide +kernel
def t142813 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t142813_ok : checkTreeNode 11 72 11 [2,0,1,7,5,10,4,0,6,3] [] [] t142813 = true := by
  decide +kernel
def t142812 : CertTree := (.conflictDup 0 2 3 5)
theorem t142812_ok : checkTreeNode 11 72 11 [2,10,1,7,5,0,4,0,6,3] [] [] t142812 = true := by
  decide +kernel
def t142811 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142811_ok : checkTreeNode 11 72 11 [2,0,1,7,5,0,4,0,6,3] [10] [] t142811 = true := by
  decide +kernel
def t142810 : CertTree := (.branch false t177224 [(3,t177225),(5,t177226),(7,t177227)])
theorem t142810_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,4,0,10,3] [] [] t142810 = true := by
  dsimp only [t142810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177224_ok,t177225_ok,t177226_ok,t177227_ok]
  decide +kernel
def t142809 : CertTree := (.branch false t177220 [(3,t177221),(5,t177222),(8,t177223)])
theorem t142809_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,4,10,0,3] [] [] t142809 = true := by
  dsimp only [t142809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177220_ok,t177221_ok,t177222_ok,t177223_ok]
  decide +kernel
def t142808 : CertTree := (.branch false t177216 [(3,t177217),(7,t177218),(8,t177219)])
theorem t142808_ok : checkTreeNode 11 72 11 [2,6,1,0,5,10,4,0,0,3] [] [] t142808 = true := by
  dsimp only [t142808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177216_ok,t177217_ok,t177218_ok,t177219_ok]
  decide +kernel
def t142807 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t142807_ok : checkTreeNode 11 72 11 [2,6,1,10,5,0,4,0,0,3] [] [] t142807 = true := by
  decide +kernel
def t142806 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t142806_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,4,0,0,3] [10] [] t142806 = true := by
  decide +kernel
def t103400 : CertTree := (.conflictDup 4 7 7 10)
theorem t103400_ok : checkTreeNode 11 72 10 [2,0,1,0,7,6,4,9,5,3] [] [] t103400 = true := by
  decide +kernel
def t103399 : CertTree := (.conflictDup 2 4 5 7)
theorem t103399_ok : checkTreeNode 11 72 10 [2,0,1,9,7,6,4,0,5,3] [] [] t103399 = true := by
  decide +kernel
def t103398 : CertTree := (.conflictDup 1 3 5 7)
theorem t103398_ok : checkTreeNode 11 72 10 [2,9,1,0,7,6,4,0,5,3] [] [] t103398 = true := by
  decide +kernel
def t103397 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103397_ok : checkTreeNode 11 72 10 [2,0,1,0,7,6,4,0,5,3] [9] [] t103397 = true := by
  decide +kernel
def t103396 : CertTree := (.conflictDup 4 7 7 10)
theorem t103396_ok : checkTreeNode 11 72 10 [2,0,1,0,6,7,4,9,5,3] [] [] t103396 = true := by
  decide +kernel
def t103395 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103395_ok : checkTreeNode 11 72 10 [2,0,1,9,6,7,4,0,5,3] [] [] t103395 = true := by
  decide +kernel
def t103394 : CertTree := (.conflictDup 0 2 5 7)
theorem t103394_ok : checkTreeNode 11 72 10 [2,9,1,0,6,7,4,0,5,3] [] [] t103394 = true := by
  decide +kernel
def t103393 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103393_ok : checkTreeNode 11 72 10 [2,0,1,0,6,7,4,0,5,3] [9] [] t103393 = true := by
  decide +kernel
def t103392 : CertTree := (.branch false t142827 [(1,t142828),(4,t142829),(5,t142830)])
theorem t103392_ok : checkTreeNode 11 72 10 [2,0,1,6,0,0,4,9,5,3] [] [] t103392 = true := by
  dsimp only [t103392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142827_ok,t142828_ok,t142829_ok,t142830_ok]
  decide +kernel
def t103391 : CertTree := (.branch false t142823 [(1,t142824),(4,t142825),(7,t142826)])
theorem t103391_ok : checkTreeNode 11 72 10 [2,0,1,6,0,9,4,0,5,3] [] [] t103391 = true := by
  dsimp only [t103391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142823_ok,t142824_ok,t142825_ok,t142826_ok]
  decide +kernel
def t103390 : CertTree := (.branch false t142819 [(1,t142820),(5,t142821),(7,t142822)])
theorem t103390_ok : checkTreeNode 11 72 10 [2,0,1,6,9,0,4,0,5,3] [] [] t103390 = true := by
  dsimp only [t103390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142819_ok,t142820_ok,t142821_ok,t142822_ok]
  decide +kernel
def t103389 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t103389_ok : checkTreeNode 11 72 10 [2,9,1,6,0,0,4,0,5,3] [] [] t103389 = true := by
  decide +kernel
def t103388 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103388_ok : checkTreeNode 11 72 10 [2,0,1,6,0,0,4,0,5,3] [9] [] t103388 = true := by
  decide +kernel
def t103387 : CertTree := (.branch false t142815 [(1,t142816),(4,t142817),(7,t142818)])
theorem t103387_ok : checkTreeNode 11 72 10 [2,0,1,6,0,5,4,0,8,3] [] [] t103387 = true := by
  dsimp only [t103387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142815_ok,t142816_ok,t142817_ok,t142818_ok]
  decide +kernel
def t103386 : CertTree := (.branch false t142811 [(1,t142812),(5,t142813),(7,t142814)])
theorem t103386_ok : checkTreeNode 11 72 10 [2,0,1,7,5,0,4,0,6,3] [] [] t103386 = true := by
  dsimp only [t103386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142811_ok,t142812_ok,t142813_ok,t142814_ok]
  decide +kernel
def t103385 : CertTree := (.branch false t142806 [(3,t142807),(5,t142808),(7,t142809),(8,t142810)])
theorem t103385_ok : checkTreeNode 11 72 10 [2,6,1,0,5,0,4,0,0,3] [] [] t103385 = true := by
  dsimp only [t103385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142806_ok,t142807_ok,t142808_ok,t142809_ok,t142810_ok]
  decide +kernel
def t103384 : CertTree := (.dual 10002 [(1389,p 0x1e314818a3122082),(278,p 0x14a5122082)] [])
theorem t103384_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,4,9,7,3] [] [] t103384 = true := by
  decide +kernel
def t103383 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103383_ok : checkTreeNode 11 72 10 [2,0,1,5,9,8,4,0,7,3] [] [] t103383 = true := by
  decide +kernel
def t103382 : CertTree := (.conflictDup 1 3 8 10)
theorem t103382_ok : checkTreeNode 11 72 10 [2,9,1,5,0,8,4,0,7,3] [] [] t103382 = true := by
  decide +kernel
def t103381 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103381_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,4,0,7,3] [9] [] t103381 = true := by
  decide +kernel
def t64217 : CertTree := (.branch false t103397 [(1,t103398),(3,t103399),(7,t103400)])
theorem t64217_ok : checkTreeNode 11 72 9 [2,0,1,0,7,6,4,0,5,3] [] [] t64217 = true := by
  dsimp only [t64217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103397_ok,t103398_ok,t103399_ok,t103400_ok]
  decide +kernel
def t64216 : CertTree := (.branch false t103393 [(1,t103394),(3,t103395),(7,t103396)])
theorem t64216_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,4,0,5,3] [] [] t64216 = true := by
  dsimp only [t64216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103393_ok,t103394_ok,t103395_ok,t103396_ok]
  decide +kernel
def t64215 : CertTree := (.branch false t103388 [(1,t103389),(4,t103390),(5,t103391),(7,t103392)])
theorem t64215_ok : checkTreeNode 11 72 9 [2,0,1,6,0,0,4,0,5,3] [] [] t64215 = true := by
  dsimp only [t64215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103388_ok,t103389_ok,t103390_ok,t103391_ok,t103392_ok]
  decide +kernel
def t64214 : CertTree := (.conflictDup 4 7 7 9)
theorem t64214_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,4,8,7,3] [] [] t64214 = true := by
  decide +kernel
def t64213 : CertTree := (.conflictDup 2 4 5 7)
theorem t64213_ok : checkTreeNode 11 72 9 [2,0,1,8,6,5,4,0,7,3] [] [] t64213 = true := by
  decide +kernel
def t64212 : CertTree := (.conflictDup 0 2 8 10)
theorem t64212_ok : checkTreeNode 11 72 9 [2,8,1,0,6,5,4,0,7,3] [] [] t64212 = true := by
  decide +kernel
def t64211 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64211_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,4,0,7,3] [8] [] t64211 = true := by
  decide +kernel
def t64210 : CertTree := (.advance 5 7 t103387)
theorem t64210_ok : checkTreeNode 11 72 9 [2,0,1,6,0,5,4,0,8,3] [] [] t64210 = true := by
  dsimp only [t64210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103387_ok]
  decide +kernel
def t64209 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t64209_ok : checkTreeNode 11 72 9 [2,0,1,6,0,5,4,8,0,3] [] [] t64209 = true := by
  decide +kernel
def t64208 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t64208_ok : checkTreeNode 11 72 9 [2,0,1,6,8,5,4,0,0,3] [] [] t64208 = true := by
  decide +kernel
def t64207 : CertTree := (.conflictDup 1 3 5 7)
theorem t64207_ok : checkTreeNode 11 72 9 [2,8,1,6,0,5,4,0,0,3] [] [] t64207 = true := by
  decide +kernel
def t64206 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t64206_ok : checkTreeNode 11 72 9 [2,0,1,6,0,5,4,0,0,3] [8] [] t64206 = true := by
  decide +kernel
def t64205 : CertTree := (.conflictDup 4 6 6 8)
theorem t64205_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,4,8,6,3] [] [] t64205 = true := by
  decide +kernel
def t64204 : CertTree := (.conflictDup 2 4 8 10)
theorem t64204_ok : checkTreeNode 11 72 9 [2,0,1,8,5,7,4,0,6,3] [] [] t64204 = true := by
  decide +kernel
def t64203 : CertTree := (.conflictDup 1 3 8 10)
theorem t64203_ok : checkTreeNode 11 72 9 [2,8,1,0,5,7,4,0,6,3] [] [] t64203 = true := by
  decide +kernel
def t64202 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64202_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,4,0,6,3] [8] [] t64202 = true := by
  decide +kernel
def t64201 : CertTree := (.advance 8 10 t103386)
theorem t64201_ok : checkTreeNode 11 72 9 [2,0,1,7,5,0,4,0,6,3] [] [] t64201 = true := by
  dsimp only [t64201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103386_ok]
  decide +kernel
def t64200 : CertTree := (.advance 0 3 t103385)
theorem t64200_ok : checkTreeNode 11 72 9 [2,6,1,0,5,0,4,0,0,3] [] [] t64200 = true := by
  dsimp only [t64200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103385_ok]
  decide +kernel
def t64199 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t64199_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,4,8,7,3] [] [] t64199 = true := by
  decide +kernel
def t64198 : CertTree := (.branch false t103381 [(1,t103382),(4,t103383),(7,t103384)])
theorem t64198_ok : checkTreeNode 11 72 9 [2,0,1,5,0,8,4,0,7,3] [] [] t64198 = true := by
  dsimp only [t64198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103381_ok,t103382_ok,t103383_ok,t103384_ok]
  decide +kernel
def t64197 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64197_ok : checkTreeNode 11 72 9 [2,0,1,5,8,0,4,0,7,3] [] [] t64197 = true := by
  decide +kernel
def t64196 : CertTree := (.conflictDup 0 2 8 10)
theorem t64196_ok : checkTreeNode 11 72 9 [2,8,1,5,0,0,4,0,7,3] [] [] t64196 = true := by
  decide +kernel
def t64195 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64195_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,4,0,7,3] [8] [] t64195 = true := by
  decide +kernel
def t64194 : CertTree := (.conflictDup 5 7 8 10)
theorem t64194_ok : checkTreeNode 11 72 9 [2,0,1,5,0,7,4,0,8,3] [] [] t64194 = true := by
  decide +kernel
def t64193 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t64193_ok : checkTreeNode 11 72 9 [2,0,1,5,0,7,4,8,0,3] [] [] t64193 = true := by
  decide +kernel
def t64192 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t64192_ok : checkTreeNode 11 72 9 [2,0,1,5,8,7,4,0,0,3] [] [] t64192 = true := by
  decide +kernel
def t64191 : CertTree := (.conflictDup 0 3 5 7)
theorem t64191_ok : checkTreeNode 11 72 9 [2,8,1,5,0,7,4,0,0,3] [] [] t64191 = true := by
  decide +kernel
def t64190 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t64190_ok : checkTreeNode 11 72 9 [2,0,1,5,0,7,4,0,0,3] [8] [] t64190 = true := by
  decide +kernel
def t33191 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t33191_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,4,7,5,3] [] [] t33191 = true := by
  decide +kernel
def t33190 : CertTree := (.advance 8 10 t64217)
theorem t33190_ok : checkTreeNode 11 72 8 [2,0,1,0,7,6,4,0,5,3] [] [] t33190 = true := by
  dsimp only [t33190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64217_ok]
  decide +kernel
def t33189 : CertTree := (.conflictDup 2 4 8 10)
theorem t33189_ok : checkTreeNode 11 72 8 [2,0,1,7,0,6,4,0,5,3] [] [] t33189 = true := by
  decide +kernel
def t33188 : CertTree := (.conflictDup 1 3 8 10)
theorem t33188_ok : checkTreeNode 11 72 8 [2,7,1,0,0,6,4,0,5,3] [] [] t33188 = true := by
  decide +kernel
def t33187 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33187_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,4,0,5,3] [7] [] t33187 = true := by
  decide +kernel
def t33186 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33186_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,4,7,5,3] [] [] t33186 = true := by
  decide +kernel
def t33185 : CertTree := (.advance 8 10 t64216)
theorem t33185_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,4,0,5,3] [] [] t33185 = true := by
  dsimp only [t33185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64216_ok]
  decide +kernel
def t33184 : CertTree := (.conflictDup 2 4 8 10)
theorem t33184_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,4,0,5,3] [] [] t33184 = true := by
  decide +kernel
def t33183 : CertTree := (.conflictDup 1 3 8 10)
theorem t33183_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,4,0,5,3] [] [] t33183 = true := by
  decide +kernel
def t33182 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33182_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,4,0,5,3] [7] [] t33182 = true := by
  decide +kernel
def t33181 : CertTree := (.advance 8 10 t64215)
theorem t33181_ok : checkTreeNode 11 72 8 [2,0,1,6,0,0,4,0,5,3] [] [] t33181 = true := by
  dsimp only [t33181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64215_ok]
  decide +kernel
def t33180 : CertTree := (.conflictDup 5 7 8 10)
theorem t33180_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,4,5,7,3] [] [] t33180 = true := by
  decide +kernel
def t33179 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t33179_ok : checkTreeNode 11 72 8 [2,0,1,0,7,6,4,5,0,3] [] [] t33179 = true := by
  decide +kernel
def t33178 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t33178_ok : checkTreeNode 11 72 8 [2,0,1,7,0,6,4,5,0,3] [] [] t33178 = true := by
  decide +kernel
def t33177 : CertTree := (.conflictDup 0 2 6 8)
theorem t33177_ok : checkTreeNode 11 72 8 [2,7,1,0,0,6,4,5,0,3] [] [] t33177 = true := by
  decide +kernel
def t33176 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33176_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,4,5,0,3] [7] [] t33176 = true := by
  decide +kernel
def t33175 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33175_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,4,5,7,3] [] [] t33175 = true := by
  decide +kernel
def t33174 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t33174_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,4,5,0,3] [] [] t33174 = true := by
  decide +kernel
def t33173 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t33173_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,4,5,0,3] [] [] t33173 = true := by
  decide +kernel
def t33172 : CertTree := (.conflictDup 0 2 6 8)
theorem t33172_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,4,5,0,3] [] [] t33172 = true := by
  decide +kernel
def t33171 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t33171_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,4,5,0,3] [7] [] t33171 = true := by
  decide +kernel
def t33170 : CertTree := (.conflictDup 6 8 8 10)
theorem t33170_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,4,6,7,3] [] [] t33170 = true := by
  decide +kernel
def t33169 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t33169_ok : checkTreeNode 11 72 8 [2,0,1,0,7,5,4,6,0,3] [] [] t33169 = true := by
  decide +kernel
def t33168 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t33168_ok : checkTreeNode 11 72 8 [2,0,1,7,0,5,4,6,0,3] [] [] t33168 = true := by
  decide +kernel
def t33167 : CertTree := (.conflictDup 0 3 6 8)
theorem t33167_ok : checkTreeNode 11 72 8 [2,7,1,0,0,5,4,6,0,3] [] [] t33167 = true := by
  decide +kernel
def t33166 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33166_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,4,6,0,3] [7] [] t33166 = true := by
  decide +kernel
def t33165 : CertTree := (.branch false t64211 [(1,t64212),(3,t64213),(7,t64214)])
theorem t33165_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,4,0,7,3] [] [] t33165 = true := by
  dsimp only [t33165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64211_ok,t64212_ok,t64213_ok,t64214_ok]
  decide +kernel
def t33164 : CertTree := (.conflictDup 4 6 6 8)
theorem t33164_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,4,7,0,3] [] [] t33164 = true := by
  decide +kernel
def t33163 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t33163_ok : checkTreeNode 11 72 8 [2,0,1,7,6,5,4,0,0,3] [] [] t33163 = true := by
  decide +kernel
def t33162 : CertTree := (.conflictDup 0 2 5 7)
theorem t33162_ok : checkTreeNode 11 72 8 [2,7,1,0,6,5,4,0,0,3] [] [] t33162 = true := by
  decide +kernel
def t33161 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t33161_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,4,0,0,3] [7] [] t33161 = true := by
  decide +kernel
def t33160 : CertTree := (.branch false t64206 [(1,t64207),(4,t64208),(7,t64209),(8,t64210)])
theorem t33160_ok : checkTreeNode 11 72 8 [2,0,1,6,0,5,4,0,0,3] [] [] t33160 = true := by
  dsimp only [t33160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64206_ok,t64207_ok,t64208_ok,t64209_ok,t64210_ok]
  decide +kernel
def t33159 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t33159_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,4,7,6,3] [] [] t33159 = true := by
  decide +kernel
def t33158 : CertTree := (.branch false t64202 [(1,t64203),(3,t64204),(7,t64205)])
theorem t33158_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,4,0,6,3] [] [] t33158 = true := by
  dsimp only [t33158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64202_ok,t64203_ok,t64204_ok,t64205_ok]
  decide +kernel
def t33157 : CertTree := (.advance 2 4 t64201)
theorem t33157_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,4,0,6,3] [] [] t33157 = true := by
  dsimp only [t33157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64201_ok]
  decide +kernel
def t33156 : CertTree := (.conflictDup 0 2 8 10)
theorem t33156_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,4,0,6,3] [] [] t33156 = true := by
  decide +kernel
def t33155 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33155_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,4,0,6,3] [7] [] t33155 = true := by
  decide +kernel
def t33154 : CertTree := (.conflictDup 6 8 8 10)
theorem t33154_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,4,6,7,3] [] [] t33154 = true := by
  decide +kernel
def t33153 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t33153_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,4,6,0,3] [] [] t33153 = true := by
  decide +kernel
def t33152 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t33152_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,4,6,0,3] [] [] t33152 = true := by
  decide +kernel
def t33151 : CertTree := (.conflictDup 0 3 6 8)
theorem t33151_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,4,6,0,3] [] [] t33151 = true := by
  decide +kernel
def t33150 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t33150_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,4,6,0,3] [7] [] t33150 = true := by
  decide +kernel
def t33149 : CertTree := (.conflictDup 5 7 8 10)
theorem t33149_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,4,0,7,3] [] [] t33149 = true := by
  decide +kernel
def t33148 : CertTree := (.conflictDup 4 6 6 8)
theorem t33148_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,4,7,0,3] [] [] t33148 = true := by
  decide +kernel
def t33147 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t33147_ok : checkTreeNode 11 72 8 [2,0,1,7,5,6,4,0,0,3] [] [] t33147 = true := by
  decide +kernel
def t33146 : CertTree := (.conflictDup 0 3 5 7)
theorem t33146_ok : checkTreeNode 11 72 8 [2,7,1,0,5,6,4,0,0,3] [] [] t33146 = true := by
  decide +kernel
def t33145 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t33145_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,4,0,0,3] [7] [] t33145 = true := by
  decide +kernel
def t33144 : CertTree := (.advance 0 2 t64200)
theorem t33144_ok : checkTreeNode 11 72 8 [2,6,1,0,5,0,4,0,0,3] [] [] t33144 = true := by
  dsimp only [t33144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64200_ok]
  decide +kernel
def t33143 : CertTree := (.branch false t64195 [(1,t64196),(4,t64197),(5,t64198),(7,t64199)])
theorem t33143_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,4,0,7,3] [] [] t33143 = true := by
  dsimp only [t33143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64195_ok,t64196_ok,t64197_ok,t64198_ok,t64199_ok]
  decide +kernel
def t33142 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t33142_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,4,7,0,3] [] [] t33142 = true := by
  decide +kernel
def t33141 : CertTree := (.branch false t64190 [(1,t64191),(4,t64192),(7,t64193),(8,t64194)])
theorem t33141_ok : checkTreeNode 11 72 8 [2,0,1,5,0,7,4,0,0,3] [] [] t33141 = true := by
  dsimp only [t33141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64190_ok,t64191_ok,t64192_ok,t64193_ok,t64194_ok]
  decide +kernel
def t33140 : CertTree := (.dual 9999 [(385,p 0xaaa520e44731439881cc3162882),(769,p 0x555290722398a18c4122082),(384,p 0x55525071e398a18c4122082)] [])
theorem t33140_ok : checkTreeNode 11 72 8 [2,0,1,5,7,0,4,0,0,3] [] [] t33140 = true := by
  decide +kernel
def t33139 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t33139_ok : checkTreeNode 11 72 8 [2,7,1,5,0,0,4,0,0,3] [] [] t33139 = true := by
  decide +kernel
def t33138 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t33138_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,4,0,0,3] [7] [] t33138 = true := by
  decide +kernel
def t14315 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14315_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,4,6,5,3] [] [] t14315 = true := by
  decide +kernel
def t14314 : CertTree := (.branch false t33187 [(1,t33188),(3,t33189),(4,t33190),(7,t33191)])
theorem t14314_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,4,0,5,3] [] [] t14314 = true := by
  dsimp only [t14314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33187_ok,t33188_ok,t33189_ok,t33190_ok,t33191_ok]
  decide +kernel
def t14313 : CertTree := (.branch false t33182 [(1,t33183),(3,t33184),(5,t33185),(7,t33186)])
theorem t14313_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,4,0,5,3] [] [] t14313 = true := by
  dsimp only [t14313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33182_ok,t33183_ok,t33184_ok,t33185_ok,t33186_ok]
  decide +kernel
def t14312 : CertTree := (.advance 2 4 t33181)
theorem t14312_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,4,0,5,3] [] [] t14312 = true := by
  dsimp only [t14312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33181_ok]
  decide +kernel
def t14311 : CertTree := (.conflictDup 0 2 8 10)
theorem t14311_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,4,0,5,3] [] [] t14311 = true := by
  decide +kernel
def t14310 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14310_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,4,0,5,3] [6] [] t14310 = true := by
  decide +kernel
def t14309 : CertTree := (.conflictDup 6 8 8 10)
theorem t14309_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,4,5,6,3] [] [] t14309 = true := by
  decide +kernel
def t14308 : CertTree := (.branch false t33176 [(1,t33177),(3,t33178),(4,t33179),(8,t33180)])
theorem t14308_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,4,5,0,3] [] [] t14308 = true := by
  dsimp only [t14308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33176_ok,t33177_ok,t33178_ok,t33179_ok,t33180_ok]
  decide +kernel
def t14307 : CertTree := (.branch false t33171 [(1,t33172),(3,t33173),(5,t33174),(8,t33175)])
theorem t14307_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,4,5,0,3] [] [] t14307 = true := by
  dsimp only [t14307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33171_ok,t33172_ok,t33173_ok,t33174_ok,t33175_ok]
  decide +kernel
def t14306 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t14306_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,4,5,0,3] [] [] t14306 = true := by
  decide +kernel
def t14305 : CertTree := (.conflictDup 0 3 6 8)
theorem t14305_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,4,5,0,3] [] [] t14305 = true := by
  decide +kernel
def t14304 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t14304_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,4,5,0,3] [6] [] t14304 = true := by
  decide +kernel
def t14303 : CertTree := (.conflictDup 5 7 8 10)
theorem t14303_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,4,0,6,3] [] [] t14303 = true := by
  decide +kernel
def t14302 : CertTree := (.branch false t33166 [(1,t33167),(3,t33168),(4,t33169),(8,t33170)])
theorem t14302_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,4,6,0,3] [] [] t14302 = true := by
  dsimp only [t14302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33166_ok,t33167_ok,t33168_ok,t33169_ok,t33170_ok]
  decide +kernel
def t14301 : CertTree := (.branch false t33161 [(1,t33162),(3,t33163),(7,t33164),(8,t33165)])
theorem t14301_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,4,0,0,3] [] [] t14301 = true := by
  dsimp only [t14301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33161_ok,t33162_ok,t33163_ok,t33164_ok,t33165_ok]
  decide +kernel
def t14300 : CertTree := (.advance 2 4 t33160)
theorem t14300_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,4,0,0,3] [] [] t14300 = true := by
  dsimp only [t14300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33160_ok]
  decide +kernel
def t14299 : CertTree := (.conflictDup 0 3 5 7)
theorem t14299_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,4,0,0,3] [] [] t14299 = true := by
  decide +kernel
def t14298 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14298_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,4,0,0,3] [6] [] t14298 = true := by
  decide +kernel
def t14297 : CertTree := (.branch false t33155 [(1,t33156),(3,t33157),(5,t33158),(7,t33159)])
theorem t14297_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,4,0,6,3] [] [] t14297 = true := by
  dsimp only [t14297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33155_ok,t33156_ok,t33157_ok,t33158_ok,t33159_ok]
  decide +kernel
def t14296 : CertTree := (.branch false t33150 [(1,t33151),(3,t33152),(5,t33153),(8,t33154)])
theorem t14296_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,4,6,0,3] [] [] t14296 = true := by
  dsimp only [t14296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33150_ok,t33151_ok,t33152_ok,t33153_ok,t33154_ok]
  decide +kernel
def t14295 : CertTree := (.branch false t33145 [(1,t33146),(3,t33147),(7,t33148),(8,t33149)])
theorem t14295_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,4,0,0,3] [] [] t14295 = true := by
  dsimp only [t14295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33145_ok,t33146_ok,t33147_ok,t33148_ok,t33149_ok]
  decide +kernel
def t14294 : CertTree := (.dual 20 [(1,p 0xaaa520e44731439881cc3162882),(1,p 0x555290722398a18c4122082),(1,p 0x55529071e398a18c4122082),(2,p 0x4a52)] [])
theorem t14294_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,4,0,0,3] [] [] t14294 = true := by
  decide +kernel
def t14293 : CertTree := (.advance 1 3 t33144)
theorem t14293_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,4,0,0,3] [] [] t14293 = true := by
  dsimp only [t14293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33144_ok]
  decide +kernel
def t14292 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14292_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,4,0,0,3] [6] [] t14292 = true := by
  decide +kernel
def t14291 : CertTree := (.branch false t33138 [(1,t33139),(4,t33140),(5,t33141),(7,t33142),(8,t33143)])
theorem t14291_ok : checkTreeNode 11 72 7 [2,0,1,5,0,0,4,0,0,3] [] [] t14291 = true := by
  dsimp only [t14291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33138_ok,t33139_ok,t33140_ok,t33141_ok,t33142_ok,t33143_ok]
  decide +kernel
def t4695 : CertTree := (.branch false t14310 [(1,t14311),(3,t14312),(4,t14313),(5,t14314),(7,t14315)])
theorem t4695_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,4,0,5,3] [] [] t4695 = true := by
  dsimp only [t4695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14310_ok,t14311_ok,t14312_ok,t14313_ok,t14314_ok,t14315_ok]
  decide +kernel
def t4694 : CertTree := (.branch false t14304 [(1,t14305),(3,t14306),(4,t14307),(5,t14308),(8,t14309)])
theorem t4694_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,4,5,0,3] [] [] t4694 = true := by
  dsimp only [t4694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14304_ok,t14305_ok,t14306_ok,t14307_ok,t14308_ok,t14309_ok]
  decide +kernel
def t4693 : CertTree := (.branch false t14298 [(1,t14299),(3,t14300),(4,t14301),(7,t14302),(8,t14303)])
theorem t4693_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,4,0,0,3] [] [] t4693 = true := by
  dsimp only [t4693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14298_ok,t14299_ok,t14300_ok,t14301_ok,t14302_ok,t14303_ok]
  decide +kernel
def t4692 : CertTree := (.branch false t14292 [(1,t14293),(3,t14294),(5,t14295),(7,t14296),(8,t14297)])
theorem t4692_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,4,0,0,3] [] [] t4692 = true := by
  dsimp only [t4692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14292_ok,t14293_ok,t14294_ok,t14295_ok,t14296_ok,t14297_ok]
  decide +kernel
def t4691 : CertTree := (.advance 2 4 t14291)
theorem t4691_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,4,0,0,3] [] [] t4691 = true := by
  dsimp only [t4691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14291_ok]
  decide +kernel
def t4690 : CertTree := (.dual 2 [(1,p 0x55121071e5922106),(1,p 0x294a)] [])
theorem t4690_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,4,0,0,3] [] [] t4690 = true := by
  decide +kernel
def t4689 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t4689_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,4,0,0,3] [5] [] t4689 = true := by
  decide +kernel
def t1181 : CertTree := (.branch false t4689 [(1,t4690),(3,t4691),(4,t4692),(5,t4693),(7,t4694),(8,t4695)])
theorem t1181_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,4,0,0,3] [] [] t1181 = true := by
  dsimp only [t1181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4689_ok,t4690_ok,t4691_ok,t4692_ok,t4693_ok,t4694_ok,t4695_ok]
  decide +kernel
end Pure11L72
