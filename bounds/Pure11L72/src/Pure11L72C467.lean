import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226543 : CertTree := (.conflictDup 4 6 7 10)
theorem t226543_ok : checkTreeNode 11 72 16 [1,10,3,5,12,9,7,15,2,4] [] [] t226543 = true := by
  decide +kernel
def t226542 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226542_ok : checkTreeNode 11 72 16 [1,10,3,5,12,9,7,0,2,4] [15] [] t226542 = true := by
  decide +kernel
def t221932 : CertTree := (.conflictDup 2 4 7 9)
theorem t221932_ok : checkTreeNode 11 72 15 [1,8,3,13,5,10,7,14,2,4] [] [] t221932 = true := by
  decide +kernel
def t221931 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221931_ok : checkTreeNode 11 72 15 [1,8,3,13,5,10,7,0,2,4] [14] [] t221931 = true := by
  decide +kernel
def t221930 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221930_ok : checkTreeNode 11 72 15 [1,8,3,0,5,10,7,14,2,4] [13] [] t221930 = true := by
  decide +kernel
def t221929 : CertTree := (.conflictDup 2 4 5 7)
theorem t221929_ok : checkTreeNode 11 72 15 [1,8,3,14,5,10,7,0,2,4] [13] [] t221929 = true := by
  decide +kernel
def t221928 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t221928_ok : checkTreeNode 11 72 15 [1,8,3,0,5,10,7,0,2,4] [14,13] [] t221928 = true := by
  decide +kernel
def t221927 : CertTree := (.conflictDup 0 5 6 10)
theorem t221927_ok : checkTreeNode 11 72 15 [1,8,3,10,5,0,7,14,2,4] [] [] t221927 = true := by
  decide +kernel
def t221926 : CertTree := (.conflictDup 1 4 5 7)
theorem t221926_ok : checkTreeNode 11 72 15 [1,8,3,10,5,14,7,0,2,4] [] [] t221926 = true := by
  decide +kernel
def t221925 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t221925_ok : checkTreeNode 11 72 15 [1,8,3,10,5,0,7,0,2,4] [14] [] t221925 = true := by
  decide +kernel
def t221924 : CertTree := (.conflictDup 3 5 7 10)
theorem t221924_ok : checkTreeNode 11 72 15 [1,7,3,14,5,12,9,13,2,4] [] [] t221924 = true := by
  decide +kernel
def t221923 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221923_ok : checkTreeNode 11 72 15 [1,7,3,0,5,12,9,13,2,4] [14] [] t221923 = true := by
  decide +kernel
def t221922 : CertTree := (.branch false t226542 [(7,t226543)])
theorem t221922_ok : checkTreeNode 11 72 15 [1,10,3,5,12,9,7,0,2,4] [] [] t221922 = true := by
  dsimp only [t221922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226542_ok,t226543_ok]
  decide +kernel
def t211158 : CertTree := (.conflictDup 4 6 7 9)
theorem t211158_ok : checkTreeNode 11 72 14 [1,8,3,0,5,10,7,13,2,4] [] [] t211158 = true := by
  decide +kernel
def t211157 : CertTree := (.branch false t221931 [(7,t221932)])
theorem t211157_ok : checkTreeNode 11 72 14 [1,8,3,13,5,10,7,0,2,4] [] [] t211157 = true := by
  dsimp only [t211157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221931_ok,t221932_ok]
  decide +kernel
def t211156 : CertTree := (.branch false t221928 [(3,t221929),(7,t221930)])
theorem t211156_ok : checkTreeNode 11 72 14 [1,8,3,0,5,10,7,0,2,4] [13] [] t211156 = true := by
  dsimp only [t211156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221928_ok,t221929_ok,t221930_ok]
  decide +kernel
def t211155 : CertTree := (.branch false t221925 [(5,t221926),(7,t221927)])
theorem t211155_ok : checkTreeNode 11 72 14 [1,8,3,10,5,0,7,0,2,4] [] [] t211155 = true := by
  dsimp only [t211155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221925_ok,t221926_ok,t221927_ok]
  decide +kernel
def t211154 : CertTree := (.conflictDup 4 6 7 10)
theorem t211154_ok : checkTreeNode 11 72 14 [1,7,3,0,5,13,9,12,2,4] [] [] t211154 = true := by
  decide +kernel
def t211153 : CertTree := (.conflictDup 3 5 7 10)
theorem t211153_ok : checkTreeNode 11 72 14 [1,7,3,13,5,0,9,12,2,4] [] [] t211153 = true := by
  decide +kernel
def t211152 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t211152_ok : checkTreeNode 11 72 14 [1,7,3,0,5,0,9,12,2,4] [13] [] t211152 = true := by
  decide +kernel
def t211151 : CertTree := (.branch false t221923 [(3,t221924)])
theorem t211151_ok : checkTreeNode 11 72 14 [1,7,3,0,5,12,9,13,2,4] [] [] t211151 = true := by
  dsimp only [t211151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221923_ok,t221924_ok]
  decide +kernel
def t211150 : CertTree := (.conflictDup 2 5 5 7)
theorem t211150_ok : checkTreeNode 11 72 14 [1,7,3,13,5,12,9,0,2,4] [] [] t211150 = true := by
  decide +kernel
def t211149 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t211149_ok : checkTreeNode 11 72 14 [1,7,3,0,5,12,9,0,2,4] [13] [] t211149 = true := by
  decide +kernel
def t211148 : CertTree := (.conflictDup 2 4 7 9)
theorem t211148_ok : checkTreeNode 11 72 14 [1,7,3,12,5,0,9,13,2,4] [] [] t211148 = true := by
  decide +kernel
def t211147 : CertTree := (.conflictDup 1 4 5 7)
theorem t211147_ok : checkTreeNode 11 72 14 [1,7,3,12,5,13,9,0,2,4] [] [] t211147 = true := by
  decide +kernel
def t211146 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211146_ok : checkTreeNode 11 72 14 [1,7,3,12,5,0,9,0,2,4] [13] [] t211146 = true := by
  decide +kernel
def t211145 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t211145_ok : checkTreeNode 11 72 14 [1,7,3,0,5,9,12,13,2,4] [] [] t211145 = true := by
  decide +kernel
def t211144 : CertTree := (.conflictDup 2 5 5 7)
theorem t211144_ok : checkTreeNode 11 72 14 [1,7,3,13,5,9,12,0,2,4] [] [] t211144 = true := by
  decide +kernel
def t211143 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t211143_ok : checkTreeNode 11 72 14 [1,7,3,0,5,9,12,0,2,4] [13] [] t211143 = true := by
  decide +kernel
def t211142 : CertTree := (.advance 0 3 t221922)
theorem t211142_ok : checkTreeNode 11 72 14 [1,10,3,5,12,9,7,0,2,4] [] [] t211142 = true := by
  dsimp only [t211142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221922_ok]
  decide +kernel
def t190127 : CertTree := (.conflictDup 2 5 6 10)
theorem t190127_ok : checkTreeNode 11 72 13 [1,0,3,8,12,5,10,7,2,4] [] [] t190127 = true := by
  decide +kernel
def t190126 : CertTree := (.conflictDup 0 2 7 10)
theorem t190126_ok : checkTreeNode 11 72 13 [1,12,3,8,0,5,10,7,2,4] [] [] t190126 = true := by
  decide +kernel
def t190125 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190125_ok : checkTreeNode 11 72 13 [1,0,3,8,0,5,10,7,2,4] [12] [] t190125 = true := by
  decide +kernel
def t190124 : CertTree := (.conflictDup 2 5 6 9)
theorem t190124_ok : checkTreeNode 11 72 13 [1,0,3,8,10,5,12,7,2,4] [] [] t190124 = true := by
  decide +kernel
def t190123 : CertTree := (.conflictDup 0 2 7 10)
theorem t190123_ok : checkTreeNode 11 72 13 [1,12,3,8,10,5,0,7,2,4] [] [] t190123 = true := by
  decide +kernel
def t190122 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190122_ok : checkTreeNode 11 72 13 [1,0,3,8,10,5,0,7,2,4] [12] [] t190122 = true := by
  decide +kernel
def t190121 : CertTree := (.branch false t211156 [(3,t211157),(7,t211158)])
theorem t190121_ok : checkTreeNode 11 72 13 [1,8,3,0,5,10,7,0,2,4] [] [] t190121 = true := by
  dsimp only [t190121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211156_ok,t211157_ok,t211158_ok]
  decide +kernel
def t190120 : CertTree := (.advance 2 4 t211155)
theorem t190120_ok : checkTreeNode 11 72 13 [1,8,3,10,5,0,7,0,2,4] [] [] t190120 = true := by
  dsimp only [t190120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211155_ok]
  decide +kernel
def t190119 : CertTree := (.branch false t211152 [(3,t211153),(5,t211154)])
theorem t190119_ok : checkTreeNode 11 72 13 [1,7,3,0,5,0,9,12,2,4] [] [] t190119 = true := by
  dsimp only [t190119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211152_ok,t211153_ok,t211154_ok]
  decide +kernel
def t190118 : CertTree := (.branch false t211149 [(3,t211150),(7,t211151)])
theorem t190118_ok : checkTreeNode 11 72 13 [1,7,3,0,5,12,9,0,2,4] [] [] t190118 = true := by
  dsimp only [t190118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211149_ok,t211150_ok,t211151_ok]
  decide +kernel
def t190117 : CertTree := (.branch false t211146 [(5,t211147),(7,t211148)])
theorem t190117_ok : checkTreeNode 11 72 13 [1,7,3,12,5,0,9,0,2,4] [] [] t190117 = true := by
  dsimp only [t190117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211146_ok,t211147_ok,t211148_ok]
  decide +kernel
def t190116 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t190116_ok : checkTreeNode 11 72 13 [1,7,3,0,5,0,9,0,2,4] [12] [] t190116 = true := by
  decide +kernel
def t190115 : CertTree := (.conflictDup 4 6 7 9)
theorem t190115_ok : checkTreeNode 11 72 13 [1,7,3,0,5,9,0,12,2,4] [] [] t190115 = true := by
  decide +kernel
def t190114 : CertTree := (.branch false t211143 [(3,t211144),(7,t211145)])
theorem t190114_ok : checkTreeNode 11 72 13 [1,7,3,0,5,9,12,0,2,4] [] [] t190114 = true := by
  dsimp only [t190114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211143_ok,t211144_ok,t211145_ok]
  decide +kernel
def t190113 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t190113_ok : checkTreeNode 11 72 13 [1,7,3,12,5,9,0,0,2,4] [] [] t190113 = true := by
  decide +kernel
def t190112 : CertTree := (.dual 10000 [(294,p 0x2aa8e730739458a41852082102),(1471,p 0x1544739839ca2c420c2104),(588,p 0xa9e39cc24420c2104),(294,p 0x4c739c2108),(882,p 0x39ce)] [])
theorem t190112_ok : checkTreeNode 11 72 13 [1,7,3,0,5,9,0,0,2,4] [12] [] t190112 = true := by
  decide +kernel
def t190111 : CertTree := (.conflictDup 4 6 6 10)
theorem t190111_ok : checkTreeNode 11 72 13 [1,0,3,5,12,11,10,7,2,4] [] [] t190111 = true := by
  decide +kernel
def t190110 : CertTree := (.conflictDup 0 2 7 10)
theorem t190110_ok : checkTreeNode 11 72 13 [1,12,3,5,0,11,10,7,2,4] [] [] t190110 = true := by
  decide +kernel
def t190109 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190109_ok : checkTreeNode 11 72 13 [1,0,3,5,0,11,10,7,2,4] [12] [] t190109 = true := by
  decide +kernel
def t190108 : CertTree := (.conflictDup 2 5 6 9)
theorem t190108_ok : checkTreeNode 11 72 13 [1,0,3,5,12,10,11,7,2,4] [] [] t190108 = true := by
  decide +kernel
def t190107 : CertTree := (.conflictDup 0 2 7 10)
theorem t190107_ok : checkTreeNode 11 72 13 [1,12,3,5,0,10,11,7,2,4] [] [] t190107 = true := by
  decide +kernel
def t190106 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190106_ok : checkTreeNode 11 72 13 [1,0,3,5,0,10,11,7,2,4] [12] [] t190106 = true := by
  decide +kernel
def t190105 : CertTree := (.conflictDup 4 6 6 9)
theorem t190105_ok : checkTreeNode 11 72 13 [1,0,3,5,11,10,12,7,2,4] [] [] t190105 = true := by
  decide +kernel
def t190104 : CertTree := (.conflictDup 0 2 7 10)
theorem t190104_ok : checkTreeNode 11 72 13 [1,12,3,5,11,10,0,7,2,4] [] [] t190104 = true := by
  decide +kernel
def t190103 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190103_ok : checkTreeNode 11 72 13 [1,0,3,5,11,10,0,7,2,4] [12] [] t190103 = true := by
  decide +kernel
def t190102 : CertTree := (.conflictDup 4 6 6 9)
theorem t190102_ok : checkTreeNode 11 72 13 [1,0,3,5,10,11,12,7,2,4] [] [] t190102 = true := by
  decide +kernel
def t190101 : CertTree := (.conflictDup 0 2 7 10)
theorem t190101_ok : checkTreeNode 11 72 13 [1,12,3,5,10,11,0,7,2,4] [] [] t190101 = true := by
  decide +kernel
def t190100 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190100_ok : checkTreeNode 11 72 13 [1,0,3,5,10,11,0,7,2,4] [12] [] t190100 = true := by
  decide +kernel
def t190099 : CertTree := (.conflictDup 4 6 6 10)
theorem t190099_ok : checkTreeNode 11 72 13 [1,0,3,5,12,10,7,9,2,4] [] [] t190099 = true := by
  decide +kernel
def t190098 : CertTree := (.conflictDup 1 3 7 10)
theorem t190098_ok : checkTreeNode 11 72 13 [1,12,3,5,0,10,7,9,2,4] [] [] t190098 = true := by
  decide +kernel
def t190097 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190097_ok : checkTreeNode 11 72 13 [1,0,3,5,0,10,7,9,2,4] [12] [] t190097 = true := by
  decide +kernel
def t190096 : CertTree := (.conflictDup 1 4 7 10)
theorem t190096_ok : checkTreeNode 11 72 13 [1,10,3,5,0,9,7,12,2,4] [] [] t190096 = true := by
  decide +kernel
def t190095 : CertTree := (.advance 1 3 t211142)
theorem t190095_ok : checkTreeNode 11 72 13 [1,10,3,5,12,9,7,0,2,4] [] [] t190095 = true := by
  dsimp only [t190095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211142_ok]
  decide +kernel
def t190094 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190094_ok : checkTreeNode 11 72 13 [1,10,3,5,0,9,7,0,2,4] [12] [] t190094 = true := by
  decide +kernel
def t190093 : CertTree := (.conflictDup 4 6 6 8)
theorem t190093_ok : checkTreeNode 11 72 13 [1,0,3,5,12,7,10,9,2,4] [] [] t190093 = true := by
  decide +kernel
def t190092 : CertTree := (.conflictDup 1 3 7 10)
theorem t190092_ok : checkTreeNode 11 72 13 [1,12,3,5,0,7,10,9,2,4] [] [] t190092 = true := by
  decide +kernel
def t190091 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190091_ok : checkTreeNode 11 72 13 [1,0,3,5,0,7,10,9,2,4] [12] [] t190091 = true := by
  decide +kernel
def t190090 : CertTree := (.conflictDup 1 4 7 10)
theorem t190090_ok : checkTreeNode 11 72 13 [1,10,3,5,0,7,9,12,2,4] [] [] t190090 = true := by
  decide +kernel
def t190089 : CertTree := (.conflictDup 0 4 4 6)
theorem t190089_ok : checkTreeNode 11 72 13 [1,10,3,5,12,7,9,0,2,4] [] [] t190089 = true := by
  decide +kernel
def t190088 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190088_ok : checkTreeNode 11 72 13 [1,10,3,5,0,7,9,0,2,4] [12] [] t190088 = true := by
  decide +kernel
def t160337 : CertTree := (.branch false t190125 [(1,t190126),(4,t190127)])
theorem t160337_ok : checkTreeNode 11 72 12 [1,0,3,8,0,5,10,7,2,4] [] [] t160337 = true := by
  dsimp only [t160337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190125_ok,t190126_ok,t190127_ok]
  decide +kernel
def t160336 : CertTree := (.branch false t190122 [(1,t190123),(6,t190124)])
theorem t160336_ok : checkTreeNode 11 72 12 [1,0,3,8,10,5,0,7,2,4] [] [] t160336 = true := by
  dsimp only [t160336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190122_ok,t190123_ok,t190124_ok]
  decide +kernel
def t160335 : CertTree := (.conflictDup 5 7 7 9)
theorem t160335_ok : checkTreeNode 11 72 12 [1,0,3,7,9,5,8,11,2,4] [] [] t160335 = true := by
  decide +kernel
def t160334 : CertTree := (.conflictDup 0 4 4 7)
theorem t160334_ok : checkTreeNode 11 72 12 [1,11,3,7,9,5,8,0,2,4] [] [] t160334 = true := by
  decide +kernel
def t160333 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160333_ok : checkTreeNode 11 72 12 [1,0,3,7,9,5,8,0,2,4] [11] [] t160333 = true := by
  decide +kernel
def t160332 : CertTree := (.conflictDup 4 6 7 9)
theorem t160332_ok : checkTreeNode 11 72 12 [1,0,3,7,8,5,9,11,2,4] [] [] t160332 = true := by
  decide +kernel
def t160331 : CertTree := (.conflictDup 1 3 5 7)
theorem t160331_ok : checkTreeNode 11 72 12 [1,11,3,7,8,5,9,0,2,4] [] [] t160331 = true := by
  decide +kernel
def t160330 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160330_ok : checkTreeNode 11 72 12 [1,0,3,7,8,5,9,0,2,4] [11] [] t160330 = true := by
  decide +kernel
def t160329 : CertTree := (.advance 0 3 t190121)
theorem t160329_ok : checkTreeNode 11 72 12 [1,8,3,0,5,10,7,0,2,4] [] [] t160329 = true := by
  dsimp only [t160329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190121_ok]
  decide +kernel
def t160328 : CertTree := (.advance 0 3 t190120)
theorem t160328_ok : checkTreeNode 11 72 12 [1,8,3,10,5,0,7,0,2,4] [] [] t160328 = true := by
  dsimp only [t160328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190120_ok]
  decide +kernel
def t160327 : CertTree := (.conflictDup 2 4 7 10)
theorem t160327_ok : checkTreeNode 11 72 12 [1,0,3,11,5,7,9,8,2,4] [] [] t160327 = true := by
  decide +kernel
def t160326 : CertTree := (.conflictDup 1 3 7 10)
theorem t160326_ok : checkTreeNode 11 72 12 [1,11,3,0,5,7,9,8,2,4] [] [] t160326 = true := by
  decide +kernel
def t160325 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t160325_ok : checkTreeNode 11 72 12 [1,0,3,0,5,7,9,8,2,4] [11] [] t160325 = true := by
  decide +kernel
def t160324 : CertTree := (.conflictDup 5 7 7 10)
theorem t160324_ok : checkTreeNode 11 72 12 [1,0,3,7,5,9,8,11,2,4] [] [] t160324 = true := by
  decide +kernel
def t160323 : CertTree := (.conflictDup 0 4 4 7)
theorem t160323_ok : checkTreeNode 11 72 12 [1,11,3,7,5,9,8,0,2,4] [] [] t160323 = true := by
  decide +kernel
def t160322 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160322_ok : checkTreeNode 11 72 12 [1,0,3,7,5,9,8,0,2,4] [11] [] t160322 = true := by
  decide +kernel
def t160321 : CertTree := (.conflictDup 5 7 7 10)
theorem t160321_ok : checkTreeNode 11 72 12 [1,0,3,7,5,8,9,11,2,4] [] [] t160321 = true := by
  decide +kernel
def t160320 : CertTree := (.conflictDup 0 4 4 7)
theorem t160320_ok : checkTreeNode 11 72 12 [1,11,3,7,5,8,9,0,2,4] [] [] t160320 = true := by
  decide +kernel
def t160319 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160319_ok : checkTreeNode 11 72 12 [1,0,3,7,5,8,9,0,2,4] [11] [] t160319 = true := by
  decide +kernel
def t160318 : CertTree := (.branch false t190116 [(3,t190117),(5,t190118),(7,t190119)])
theorem t160318_ok : checkTreeNode 11 72 12 [1,7,3,0,5,0,9,0,2,4] [] [] t160318 = true := by
  dsimp only [t160318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190116_ok,t190117_ok,t190118_ok,t190119_ok]
  decide +kernel
def t160317 : CertTree := (.branch false t190112 [(3,t190113),(6,t190114),(7,t190115)])
theorem t160317_ok : checkTreeNode 11 72 12 [1,7,3,0,5,9,0,0,2,4] [] [] t160317 = true := by
  dsimp only [t160317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190112_ok,t190113_ok,t190114_ok,t190115_ok]
  decide +kernel
def t160316 : CertTree := (.branch false t190109 [(1,t190110),(4,t190111)])
theorem t160316_ok : checkTreeNode 11 72 12 [1,0,3,5,0,11,10,7,2,4] [] [] t160316 = true := by
  dsimp only [t160316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190109_ok,t190110_ok,t190111_ok]
  decide +kernel
def t160315 : CertTree := (.conflictDup 2 5 6 9)
theorem t160315_ok : checkTreeNode 11 72 12 [1,0,3,5,11,0,10,7,2,4] [] [] t160315 = true := by
  decide +kernel
def t160314 : CertTree := (.conflictDup 1 4 6 9)
theorem t160314_ok : checkTreeNode 11 72 12 [1,11,3,5,0,0,10,7,2,4] [] [] t160314 = true := by
  decide +kernel
def t160313 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t160313_ok : checkTreeNode 11 72 12 [1,0,3,5,0,0,10,7,2,4] [11] [] t160313 = true := by
  decide +kernel
def t160312 : CertTree := (.branch false t190106 [(1,t190107),(4,t190108)])
theorem t160312_ok : checkTreeNode 11 72 12 [1,0,3,5,0,10,11,7,2,4] [] [] t160312 = true := by
  dsimp only [t160312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190106_ok,t190107_ok,t190108_ok]
  decide +kernel
def t160311 : CertTree := (.branch false t190103 [(1,t190104),(6,t190105)])
theorem t160311_ok : checkTreeNode 11 72 12 [1,0,3,5,11,10,0,7,2,4] [] [] t160311 = true := by
  dsimp only [t160311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190103_ok,t190104_ok,t190105_ok]
  decide +kernel
def t160310 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t160310_ok : checkTreeNode 11 72 12 [1,11,3,5,0,10,0,7,2,4] [] [] t160310 = true := by
  decide +kernel
def t160309 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t160309_ok : checkTreeNode 11 72 12 [1,0,3,5,0,10,0,7,2,4] [11] [] t160309 = true := by
  decide +kernel
def t160308 : CertTree := (.conflictDup 2 5 6 8)
theorem t160308_ok : checkTreeNode 11 72 12 [1,0,3,5,10,0,11,7,2,4] [] [] t160308 = true := by
  decide +kernel
def t160307 : CertTree := (.branch false t190100 [(1,t190101),(6,t190102)])
theorem t160307_ok : checkTreeNode 11 72 12 [1,0,3,5,10,11,0,7,2,4] [] [] t160307 = true := by
  dsimp only [t160307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190100_ok,t190101_ok,t190102_ok]
  decide +kernel
def t160306 : CertTree := (.conflictDup 0 3 3 5)
theorem t160306_ok : checkTreeNode 11 72 12 [1,11,3,5,10,0,0,7,2,4] [] [] t160306 = true := by
  decide +kernel
def t160305 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t160305_ok : checkTreeNode 11 72 12 [1,0,3,5,10,0,0,7,2,4] [11] [] t160305 = true := by
  decide +kernel
def t160304 : CertTree := (.branch false t190097 [(1,t190098),(4,t190099)])
theorem t160304_ok : checkTreeNode 11 72 12 [1,0,3,5,0,10,7,9,2,4] [] [] t160304 = true := by
  dsimp only [t160304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190097_ok,t190098_ok,t190099_ok]
  decide +kernel
def t160303 : CertTree := (.conflictDup 3 6 6 10)
theorem t160303_ok : checkTreeNode 11 72 12 [1,0,3,5,10,9,7,11,2,4] [] [] t160303 = true := by
  decide +kernel
def t160302 : CertTree := (.conflictDup 1 4 4 6)
theorem t160302_ok : checkTreeNode 11 72 12 [1,11,3,5,10,9,7,0,2,4] [] [] t160302 = true := by
  decide +kernel
def t160301 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160301_ok : checkTreeNode 11 72 12 [1,0,3,5,10,9,7,0,2,4] [11] [] t160301 = true := by
  decide +kernel
def t160300 : CertTree := (.branch false t190094 [(4,t190095),(7,t190096)])
theorem t160300_ok : checkTreeNode 11 72 12 [1,10,3,5,0,9,7,0,2,4] [] [] t160300 = true := by
  dsimp only [t160300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190094_ok,t190095_ok,t190096_ok]
  decide +kernel
def t160299 : CertTree := (.branch false t190091 [(1,t190092),(4,t190093)])
theorem t160299_ok : checkTreeNode 11 72 12 [1,0,3,5,0,7,10,9,2,4] [] [] t160299 = true := by
  dsimp only [t160299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190091_ok,t190092_ok,t190093_ok]
  decide +kernel
def t160298 : CertTree := (.conflictDup 4 6 7 10)
theorem t160298_ok : checkTreeNode 11 72 12 [1,0,3,5,10,7,9,11,2,4] [] [] t160298 = true := by
  decide +kernel
def t160297 : CertTree := (.conflictDup 0 3 3 5)
theorem t160297_ok : checkTreeNode 11 72 12 [1,11,3,5,10,7,9,0,2,4] [] [] t160297 = true := by
  decide +kernel
def t160296 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160296_ok : checkTreeNode 11 72 12 [1,0,3,5,10,7,9,0,2,4] [11] [] t160296 = true := by
  decide +kernel
def t160295 : CertTree := (.branch false t190088 [(4,t190089),(7,t190090)])
theorem t160295_ok : checkTreeNode 11 72 12 [1,10,3,5,0,7,9,0,2,4] [] [] t160295 = true := by
  dsimp only [t160295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190088_ok,t190089_ok,t190090_ok]
  decide +kernel
def t160294 : CertTree := (.conflictDup 4 6 7 10)
theorem t160294_ok : checkTreeNode 11 72 12 [1,0,3,5,7,10,9,11,2,4] [] [] t160294 = true := by
  decide +kernel
def t160293 : CertTree := (.conflictDup 1 4 5 7)
theorem t160293_ok : checkTreeNode 11 72 12 [1,11,3,5,7,10,9,0,2,4] [] [] t160293 = true := by
  decide +kernel
def t160292 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160292_ok : checkTreeNode 11 72 12 [1,0,3,5,7,10,9,0,2,4] [11] [] t160292 = true := by
  decide +kernel
def t160291 : CertTree := (.conflictDup 3 6 6 8)
theorem t160291_ok : checkTreeNode 11 72 12 [1,0,3,5,7,9,10,11,2,4] [] [] t160291 = true := by
  decide +kernel
def t160290 : CertTree := (.conflictDup 1 4 5 7)
theorem t160290_ok : checkTreeNode 11 72 12 [1,11,3,5,7,9,10,0,2,4] [] [] t160290 = true := by
  decide +kernel
def t160289 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160289_ok : checkTreeNode 11 72 12 [1,0,3,5,7,9,10,0,2,4] [11] [] t160289 = true := by
  decide +kernel
def t124032 : CertTree := (.advance 2 4 t160337)
theorem t124032_ok : checkTreeNode 11 72 11 [1,0,3,8,0,5,10,7,2,4] [] [] t124032 = true := by
  dsimp only [t124032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160337_ok]
  decide +kernel
def t124031 : CertTree := (.advance 2 4 t160336)
theorem t124031_ok : checkTreeNode 11 72 11 [1,0,3,8,10,5,0,7,2,4] [] [] t124031 = true := by
  dsimp only [t124031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160336_ok]
  decide +kernel
def t124030 : CertTree := (.conflictDup 1 3 7 10)
theorem t124030_ok : checkTreeNode 11 72 11 [1,10,3,8,0,5,0,7,2,4] [] [] t124030 = true := by
  decide +kernel
def t124029 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124029_ok : checkTreeNode 11 72 11 [1,0,3,8,0,5,0,7,2,4] [10] [] t124029 = true := by
  decide +kernel
def t124028 : CertTree := (.conflictDup 5 7 7 9)
theorem t124028_ok : checkTreeNode 11 72 11 [1,0,3,8,9,5,7,10,2,4] [] [] t124028 = true := by
  decide +kernel
def t124027 : CertTree := (.conflictDup 1 4 4 7)
theorem t124027_ok : checkTreeNode 11 72 11 [1,10,3,8,9,5,7,0,2,4] [] [] t124027 = true := by
  decide +kernel
def t124026 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124026_ok : checkTreeNode 11 72 11 [1,0,3,8,9,5,7,0,2,4] [10] [] t124026 = true := by
  decide +kernel
def t124025 : CertTree := (.conflictDup 4 6 7 9)
theorem t124025_ok : checkTreeNode 11 72 11 [1,0,3,8,7,5,9,10,2,4] [] [] t124025 = true := by
  decide +kernel
def t124024 : CertTree := (.conflictDup 0 3 5 7)
theorem t124024_ok : checkTreeNode 11 72 11 [1,10,3,8,7,5,9,0,2,4] [] [] t124024 = true := by
  decide +kernel
def t124023 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124023_ok : checkTreeNode 11 72 11 [1,0,3,8,7,5,9,0,2,4] [10] [] t124023 = true := by
  decide +kernel
def t124022 : CertTree := (.branch false t160333 [(1,t160334),(7,t160335)])
theorem t124022_ok : checkTreeNode 11 72 11 [1,0,3,7,9,5,8,0,2,4] [] [] t124022 = true := by
  dsimp only [t124022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160333_ok,t160334_ok,t160335_ok]
  decide +kernel
def t124021 : CertTree := (.branch false t160330 [(1,t160331),(7,t160332)])
theorem t124021_ok : checkTreeNode 11 72 11 [1,0,3,7,8,5,9,0,2,4] [] [] t124021 = true := by
  dsimp only [t124021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160330_ok,t160331_ok,t160332_ok]
  decide +kernel
def t124020 : CertTree := (.conflictDup 4 6 6 8)
theorem t124020_ok : checkTreeNode 11 72 11 [1,0,3,0,5,10,8,7,2,4] [] [] t124020 = true := by
  decide +kernel
def t124019 : CertTree := (.conflictDup 2 4 7 10)
theorem t124019_ok : checkTreeNode 11 72 11 [1,0,3,10,5,0,8,7,2,4] [] [] t124019 = true := by
  decide +kernel
def t124018 : CertTree := (.conflictDup 1 3 7 10)
theorem t124018_ok : checkTreeNode 11 72 11 [1,10,3,0,5,0,8,7,2,4] [] [] t124018 = true := by
  decide +kernel
def t124017 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t124017_ok : checkTreeNode 11 72 11 [1,0,3,0,5,0,8,7,2,4] [10] [] t124017 = true := by
  decide +kernel
def t124016 : CertTree := (.conflictDup 2 4 7 9)
theorem t124016_ok : checkTreeNode 11 72 11 [1,0,3,9,5,8,7,10,2,4] [] [] t124016 = true := by
  decide +kernel
def t124015 : CertTree := (.conflictDup 1 3 4 6)
theorem t124015_ok : checkTreeNode 11 72 11 [1,10,3,9,5,8,7,0,2,4] [] [] t124015 = true := by
  decide +kernel
def t124014 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124014_ok : checkTreeNode 11 72 11 [1,0,3,9,5,8,7,0,2,4] [10] [] t124014 = true := by
  decide +kernel
def t124013 : CertTree := (.conflictDup 0 3 7 9)
theorem t124013_ok : checkTreeNode 11 72 11 [1,8,3,0,5,0,7,10,2,4] [] [] t124013 = true := by
  decide +kernel
def t124012 : CertTree := (.advance 1 3 t160329)
theorem t124012_ok : checkTreeNode 11 72 11 [1,8,3,0,5,10,7,0,2,4] [] [] t124012 = true := by
  dsimp only [t124012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160329_ok]
  decide +kernel
def t124011 : CertTree := (.advance 1 3 t160328)
theorem t124011_ok : checkTreeNode 11 72 11 [1,8,3,10,5,0,7,0,2,4] [] [] t124011 = true := by
  dsimp only [t124011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160328_ok]
  decide +kernel
def t124010 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t124010_ok : checkTreeNode 11 72 11 [1,8,3,0,5,0,7,0,2,4] [10] [] t124010 = true := by
  decide +kernel
def t124009 : CertTree := (.branch false t160325 [(1,t160326),(3,t160327)])
theorem t124009_ok : checkTreeNode 11 72 11 [1,0,3,0,5,7,9,8,2,4] [] [] t124009 = true := by
  dsimp only [t124009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160325_ok,t160326_ok,t160327_ok]
  decide +kernel
def t124008 : CertTree := (.branch false t160322 [(1,t160323),(7,t160324)])
theorem t124008_ok : checkTreeNode 11 72 11 [1,0,3,7,5,9,8,0,2,4] [] [] t124008 = true := by
  dsimp only [t124008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160322_ok,t160323_ok,t160324_ok]
  decide +kernel
def t124007 : CertTree := (.branch false t160319 [(1,t160320),(7,t160321)])
theorem t124007_ok : checkTreeNode 11 72 11 [1,0,3,7,5,8,9,0,2,4] [] [] t124007 = true := by
  dsimp only [t124007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160319_ok,t160320_ok,t160321_ok]
  decide +kernel
def t124006 : CertTree := (.advance 0 3 t160318)
theorem t124006_ok : checkTreeNode 11 72 11 [1,7,3,0,5,0,9,0,2,4] [] [] t124006 = true := by
  dsimp only [t124006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160318_ok]
  decide +kernel
def t124005 : CertTree := (.advance 0 3 t160317)
theorem t124005_ok : checkTreeNode 11 72 11 [1,7,3,0,5,9,0,0,2,4] [] [] t124005 = true := by
  dsimp only [t124005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160317_ok]
  decide +kernel
def t124004 : CertTree := (.branch false t160313 [(1,t160314),(4,t160315),(5,t160316)])
theorem t124004_ok : checkTreeNode 11 72 11 [1,0,3,5,0,0,10,7,2,4] [] [] t124004 = true := by
  dsimp only [t124004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160313_ok,t160314_ok,t160315_ok,t160316_ok]
  decide +kernel
def t124003 : CertTree := (.branch false t160309 [(1,t160310),(4,t160311),(6,t160312)])
theorem t124003_ok : checkTreeNode 11 72 11 [1,0,3,5,0,10,0,7,2,4] [] [] t124003 = true := by
  dsimp only [t124003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160309_ok,t160310_ok,t160311_ok,t160312_ok]
  decide +kernel
def t124002 : CertTree := (.branch false t160305 [(1,t160306),(5,t160307),(6,t160308)])
theorem t124002_ok : checkTreeNode 11 72 11 [1,0,3,5,10,0,0,7,2,4] [] [] t124002 = true := by
  dsimp only [t124002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160305_ok,t160306_ok,t160307_ok,t160308_ok]
  decide +kernel
def t124001 : CertTree := (.conflictDup 1 3 7 10)
theorem t124001_ok : checkTreeNode 11 72 11 [1,10,3,5,0,0,0,7,2,4] [] [] t124001 = true := by
  decide +kernel
def t124000 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t124000_ok : checkTreeNode 11 72 11 [1,0,3,5,0,0,0,7,2,4] [10] [] t124000 = true := by
  decide +kernel
def t123999 : CertTree := (.advance 7 9 t160304)
theorem t123999_ok : checkTreeNode 11 72 11 [1,0,3,5,0,10,7,9,2,4] [] [] t123999 = true := by
  dsimp only [t123999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160304_ok]
  decide +kernel
def t123998 : CertTree := (.conflictDup 3 5 7 10)
theorem t123998_ok : checkTreeNode 11 72 11 [1,0,3,5,10,0,7,9,2,4] [] [] t123998 = true := by
  decide +kernel
def t123997 : CertTree := (.conflictDup 0 2 7 9)
theorem t123997_ok : checkTreeNode 11 72 11 [1,10,3,5,0,0,7,9,2,4] [] [] t123997 = true := by
  decide +kernel
def t123996 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t123996_ok : checkTreeNode 11 72 11 [1,0,3,5,0,0,7,9,2,4] [10] [] t123996 = true := by
  decide +kernel
def t123995 : CertTree := (.conflictDup 5 7 7 10)
theorem t123995_ok : checkTreeNode 11 72 11 [1,0,3,5,0,9,7,10,2,4] [] [] t123995 = true := by
  decide +kernel
def t123994 : CertTree := (.branch false t160301 [(1,t160302),(7,t160303)])
theorem t123994_ok : checkTreeNode 11 72 11 [1,0,3,5,10,9,7,0,2,4] [] [] t123994 = true := by
  dsimp only [t123994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160301_ok,t160302_ok,t160303_ok]
  decide +kernel
def t123993 : CertTree := (.advance 0 2 t160300)
theorem t123993_ok : checkTreeNode 11 72 11 [1,10,3,5,0,9,7,0,2,4] [] [] t123993 = true := by
  dsimp only [t123993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160300_ok]
  decide +kernel
def t123992 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123992_ok : checkTreeNode 11 72 11 [1,0,3,5,0,9,7,0,2,4] [10] [] t123992 = true := by
  decide +kernel
def t123991 : CertTree := (.conflictDup 2 5 6 8)
theorem t123991_ok : checkTreeNode 11 72 11 [1,0,3,5,9,0,7,10,2,4] [] [] t123991 = true := by
  decide +kernel
def t123990 : CertTree := (.conflictDup 2 5 5 7)
theorem t123990_ok : checkTreeNode 11 72 11 [1,0,3,5,9,10,7,0,2,4] [] [] t123990 = true := by
  decide +kernel
def t123989 : CertTree := (.conflictDup 0 3 3 5)
theorem t123989_ok : checkTreeNode 11 72 11 [1,10,3,5,9,0,7,0,2,4] [] [] t123989 = true := by
  decide +kernel
def t123988 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t123988_ok : checkTreeNode 11 72 11 [1,0,3,5,9,0,7,0,2,4] [10] [] t123988 = true := by
  decide +kernel
def t123987 : CertTree := (.advance 7 9 t160299)
theorem t123987_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,10,9,2,4] [] [] t123987 = true := by
  dsimp only [t123987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160299_ok]
  decide +kernel
def t123986 : CertTree := (.conflictDup 3 5 7 10)
theorem t123986_ok : checkTreeNode 11 72 11 [1,0,3,5,10,7,0,9,2,4] [] [] t123986 = true := by
  decide +kernel
def t123985 : CertTree := (.conflictDup 0 2 7 9)
theorem t123985_ok : checkTreeNode 11 72 11 [1,10,3,5,0,7,0,9,2,4] [] [] t123985 = true := by
  decide +kernel
def t123984 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t123984_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,0,9,2,4] [10] [] t123984 = true := by
  decide +kernel
def t123983 : CertTree := (.conflictDup 5 7 7 10)
theorem t123983_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,9,10,2,4] [] [] t123983 = true := by
  decide +kernel
def t123982 : CertTree := (.branch false t160296 [(1,t160297),(7,t160298)])
theorem t123982_ok : checkTreeNode 11 72 11 [1,0,3,5,10,7,9,0,2,4] [] [] t123982 = true := by
  dsimp only [t123982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160296_ok,t160297_ok,t160298_ok]
  decide +kernel
def t123981 : CertTree := (.advance 0 2 t160295)
theorem t123981_ok : checkTreeNode 11 72 11 [1,10,3,5,0,7,9,0,2,4] [] [] t123981 = true := by
  dsimp only [t123981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160295_ok]
  decide +kernel
def t123980 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123980_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,9,0,2,4] [10] [] t123980 = true := by
  decide +kernel
def t123979 : CertTree := (.conflictDup 4 6 7 10)
theorem t123979_ok : checkTreeNode 11 72 11 [1,0,3,5,9,7,0,10,2,4] [] [] t123979 = true := by
  decide +kernel
def t123978 : CertTree := (.conflictDup 2 5 5 7)
theorem t123978_ok : checkTreeNode 11 72 11 [1,0,3,5,9,7,10,0,2,4] [] [] t123978 = true := by
  decide +kernel
def t123977 : CertTree := (.conflictDup 0 3 3 5)
theorem t123977_ok : checkTreeNode 11 72 11 [1,10,3,5,9,7,0,0,2,4] [] [] t123977 = true := by
  decide +kernel
def t123976 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t123976_ok : checkTreeNode 11 72 11 [1,0,3,5,9,7,0,0,2,4] [10] [] t123976 = true := by
  decide +kernel
def t123975 : CertTree := (.conflictDup 3 5 7 9)
theorem t123975_ok : checkTreeNode 11 72 11 [1,0,3,5,7,0,9,10,2,4] [] [] t123975 = true := by
  decide +kernel
def t123974 : CertTree := (.branch false t160292 [(1,t160293),(7,t160294)])
theorem t123974_ok : checkTreeNode 11 72 11 [1,0,3,5,7,10,9,0,2,4] [] [] t123974 = true := by
  dsimp only [t123974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160292_ok,t160293_ok,t160294_ok]
  decide +kernel
def t123973 : CertTree := (.dual 10001 [(1667,p 0x2a4a0e3c63143188),(1666,p 0x8420318c)] [])
theorem t123973_ok : checkTreeNode 11 72 11 [1,10,3,5,7,0,9,0,2,4] [] [] t123973 = true := by
  decide +kernel
def t123972 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t123972_ok : checkTreeNode 11 72 11 [1,0,3,5,7,0,9,0,2,4] [10] [] t123972 = true := by
  decide +kernel
def t123971 : CertTree := (.conflictDup 4 6 7 10)
theorem t123971_ok : checkTreeNode 11 72 11 [1,0,3,5,7,9,0,10,2,4] [] [] t123971 = true := by
  decide +kernel
def t123970 : CertTree := (.branch false t160289 [(1,t160290),(7,t160291)])
theorem t123970_ok : checkTreeNode 11 72 11 [1,0,3,5,7,9,10,0,2,4] [] [] t123970 = true := by
  dsimp only [t123970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160289_ok,t160290_ok,t160291_ok]
  decide +kernel
def t123969 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t123969_ok : checkTreeNode 11 72 11 [1,10,3,5,7,9,0,0,2,4] [] [] t123969 = true := by
  decide +kernel
def t123968 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t123968_ok : checkTreeNode 11 72 11 [1,0,3,5,7,9,0,0,2,4] [10] [] t123968 = true := by
  decide +kernel
def t85200 : CertTree := (.branch false t124029 [(1,t124030),(4,t124031),(6,t124032)])
theorem t85200_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,0,7,2,4] [] [] t85200 = true := by
  dsimp only [t85200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124029_ok,t124030_ok,t124031_ok,t124032_ok]
  decide +kernel
def t85199 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t85199_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,7,9,2,4] [] [] t85199 = true := by
  decide +kernel
def t85198 : CertTree := (.conflictDup 2 4 5 7)
theorem t85198_ok : checkTreeNode 11 72 10 [1,0,3,9,8,5,7,0,2,4] [] [] t85198 = true := by
  decide +kernel
def t85197 : CertTree := (.conflictDup 1 3 5 7)
theorem t85197_ok : checkTreeNode 11 72 10 [1,9,3,0,8,5,7,0,2,4] [] [] t85197 = true := by
  decide +kernel
def t85196 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85196_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,7,0,2,4] [9] [] t85196 = true := by
  decide +kernel
def t85195 : CertTree := (.conflictDup 2 4 7 9)
theorem t85195_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,7,9,2,4] [] [] t85195 = true := by
  decide +kernel
def t85194 : CertTree := (.branch false t124026 [(1,t124027),(7,t124028)])
theorem t85194_ok : checkTreeNode 11 72 10 [1,0,3,8,9,5,7,0,2,4] [] [] t85194 = true := by
  dsimp only [t85194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124026_ok,t124027_ok,t124028_ok]
  decide +kernel
def t85193 : CertTree := (.conflictDup 1 3 5 7)
theorem t85193_ok : checkTreeNode 11 72 10 [1,9,3,8,0,5,7,0,2,4] [] [] t85193 = true := by
  decide +kernel
def t85192 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85192_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,7,0,2,4] [9] [] t85192 = true := by
  decide +kernel
def t85191 : CertTree := (.conflictDup 5 7 7 10)
theorem t85191_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,9,8,2,4] [] [] t85191 = true := by
  decide +kernel
def t85190 : CertTree := (.conflictDup 2 4 4 6)
theorem t85190_ok : checkTreeNode 11 72 10 [1,0,3,9,7,5,0,8,2,4] [] [] t85190 = true := by
  decide +kernel
def t85189 : CertTree := (.conflictDup 0 2 7 9)
theorem t85189_ok : checkTreeNode 11 72 10 [1,9,3,0,7,5,0,8,2,4] [] [] t85189 = true := by
  decide +kernel
def t85188 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85188_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,0,8,2,4] [9] [] t85188 = true := by
  decide +kernel
def t85187 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t85187_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,8,9,2,4] [] [] t85187 = true := by
  decide +kernel
def t85186 : CertTree := (.conflictDup 2 4 4 6)
theorem t85186_ok : checkTreeNode 11 72 10 [1,0,3,9,7,5,8,0,2,4] [] [] t85186 = true := by
  decide +kernel
def t85185 : CertTree := (.conflictDup 0 3 5 7)
theorem t85185_ok : checkTreeNode 11 72 10 [1,9,3,0,7,5,8,0,2,4] [] [] t85185 = true := by
  decide +kernel
def t85184 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85184_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,8,0,2,4] [9] [] t85184 = true := by
  decide +kernel
def t85183 : CertTree := (.conflictDup 3 5 7 10)
theorem t85183_ok : checkTreeNode 11 72 10 [1,0,3,8,7,5,0,9,2,4] [] [] t85183 = true := by
  decide +kernel
def t85182 : CertTree := (.branch false t124023 [(1,t124024),(7,t124025)])
theorem t85182_ok : checkTreeNode 11 72 10 [1,0,3,8,7,5,9,0,2,4] [] [] t85182 = true := by
  dsimp only [t85182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124023_ok,t124024_ok,t124025_ok]
  decide +kernel
def t85181 : CertTree := (.conflictDup 1 3 4 6)
theorem t85181_ok : checkTreeNode 11 72 10 [1,9,3,8,7,5,0,0,2,4] [] [] t85181 = true := by
  decide +kernel
def t85180 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85180_ok : checkTreeNode 11 72 10 [1,0,3,8,7,5,0,0,2,4] [9] [] t85180 = true := by
  decide +kernel
def t85179 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t85179_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,8,9,2,4] [] [] t85179 = true := by
  decide +kernel
def t85178 : CertTree := (.advance 2 4 t124022)
theorem t85178_ok : checkTreeNode 11 72 10 [1,0,3,7,9,5,8,0,2,4] [] [] t85178 = true := by
  dsimp only [t85178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124022_ok]
  decide +kernel
def t85177 : CertTree := (.conflictDup 0 3 5 7)
theorem t85177_ok : checkTreeNode 11 72 10 [1,9,3,7,0,5,8,0,2,4] [] [] t85177 = true := by
  decide +kernel
def t85176 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85176_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,8,0,2,4] [9] [] t85176 = true := by
  decide +kernel
def t85175 : CertTree := (.conflictDup 3 5 7 10)
theorem t85175_ok : checkTreeNode 11 72 10 [1,0,3,7,8,5,0,9,2,4] [] [] t85175 = true := by
  decide +kernel
def t85174 : CertTree := (.advance 2 4 t124021)
theorem t85174_ok : checkTreeNode 11 72 10 [1,0,3,7,8,5,9,0,2,4] [] [] t85174 = true := by
  dsimp only [t85174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124021_ok]
  decide +kernel
def t85173 : CertTree := (.conflictDup 0 3 4 6)
theorem t85173_ok : checkTreeNode 11 72 10 [1,9,3,7,8,5,0,0,2,4] [] [] t85173 = true := by
  decide +kernel
def t85172 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85172_ok : checkTreeNode 11 72 10 [1,0,3,7,8,5,0,0,2,4] [9] [] t85172 = true := by
  decide +kernel
def t85171 : CertTree := (.branch false t124017 [(1,t124018),(3,t124019),(5,t124020)])
theorem t85171_ok : checkTreeNode 11 72 10 [1,0,3,0,5,0,8,7,2,4] [] [] t85171 = true := by
  dsimp only [t85171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124017_ok,t124018_ok,t124019_ok,t124020_ok]
  decide +kernel
def t85170 : CertTree := (.conflictDup 4 6 7 10)
theorem t85170_ok : checkTreeNode 11 72 10 [1,0,3,0,5,9,7,8,2,4] [] [] t85170 = true := by
  decide +kernel
def t85169 : CertTree := (.conflictDup 3 5 7 10)
theorem t85169_ok : checkTreeNode 11 72 10 [1,0,3,9,5,0,7,8,2,4] [] [] t85169 = true := by
  decide +kernel
def t85168 : CertTree := (.conflictDup 0 2 7 9)
theorem t85168_ok : checkTreeNode 11 72 10 [1,9,3,0,5,0,7,8,2,4] [] [] t85168 = true := by
  decide +kernel
def t85167 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t85167_ok : checkTreeNode 11 72 10 [1,0,3,0,5,0,7,8,2,4] [9] [] t85167 = true := by
  decide +kernel
def t85166 : CertTree := (.conflictDup 5 7 7 10)
theorem t85166_ok : checkTreeNode 11 72 10 [1,0,3,0,5,8,7,9,2,4] [] [] t85166 = true := by
  decide +kernel
def t85165 : CertTree := (.branch false t124014 [(1,t124015),(7,t124016)])
theorem t85165_ok : checkTreeNode 11 72 10 [1,0,3,9,5,8,7,0,2,4] [] [] t85165 = true := by
  dsimp only [t85165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124014_ok,t124015_ok,t124016_ok]
  decide +kernel
def t85164 : CertTree := (.conflictDup 0 3 4 6)
theorem t85164_ok : checkTreeNode 11 72 10 [1,9,3,0,5,8,7,0,2,4] [] [] t85164 = true := by
  decide +kernel
def t85163 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85163_ok : checkTreeNode 11 72 10 [1,0,3,0,5,8,7,0,2,4] [9] [] t85163 = true := by
  decide +kernel
def t85162 : CertTree := (.conflictDup 2 4 7 9)
theorem t85162_ok : checkTreeNode 11 72 10 [1,0,3,8,5,0,7,9,2,4] [] [] t85162 = true := by
  decide +kernel
def t85161 : CertTree := (.conflictDup 2 5 5 7)
theorem t85161_ok : checkTreeNode 11 72 10 [1,0,3,8,5,9,7,0,2,4] [] [] t85161 = true := by
  decide +kernel
def t85160 : CertTree := (.conflictDup 0 3 3 5)
theorem t85160_ok : checkTreeNode 11 72 10 [1,9,3,8,5,0,7,0,2,4] [] [] t85160 = true := by
  decide +kernel
def t85159 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85159_ok : checkTreeNode 11 72 10 [1,0,3,8,5,0,7,0,2,4] [9] [] t85159 = true := by
  decide +kernel
def t85158 : CertTree := (.branch false t124010 [(3,t124011),(5,t124012),(7,t124013)])
theorem t85158_ok : checkTreeNode 11 72 10 [1,8,3,0,5,0,7,0,2,4] [] [] t85158 = true := by
  dsimp only [t85158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124010_ok,t124011_ok,t124012_ok,t124013_ok]
  decide +kernel
def t85157 : CertTree := (.advance 7 9 t124009)
theorem t85157_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,9,8,2,4] [] [] t85157 = true := by
  dsimp only [t85157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124009_ok]
  decide +kernel
def t85156 : CertTree := (.conflictDup 3 5 7 10)
theorem t85156_ok : checkTreeNode 11 72 10 [1,0,3,9,5,7,0,8,2,4] [] [] t85156 = true := by
  decide +kernel
def t85155 : CertTree := (.conflictDup 0 2 7 9)
theorem t85155_ok : checkTreeNode 11 72 10 [1,9,3,0,5,7,0,8,2,4] [] [] t85155 = true := by
  decide +kernel
def t85154 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85154_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,0,8,2,4] [9] [] t85154 = true := by
  decide +kernel
def t85153 : CertTree := (.conflictDup 5 7 7 10)
theorem t85153_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,8,9,2,4] [] [] t85153 = true := by
  decide +kernel
def t85152 : CertTree := (.conflictDup 2 4 4 6)
theorem t85152_ok : checkTreeNode 11 72 10 [1,0,3,9,5,7,8,0,2,4] [] [] t85152 = true := by
  decide +kernel
def t85151 : CertTree := (.conflictDup 1 3 4 6)
theorem t85151_ok : checkTreeNode 11 72 10 [1,9,3,0,5,7,8,0,2,4] [] [] t85151 = true := by
  decide +kernel
def t85150 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85150_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,8,0,2,4] [9] [] t85150 = true := by
  decide +kernel
def t85149 : CertTree := (.conflictDup 2 4 7 9)
theorem t85149_ok : checkTreeNode 11 72 10 [1,0,3,8,5,7,0,9,2,4] [] [] t85149 = true := by
  decide +kernel
def t85148 : CertTree := (.conflictDup 2 5 5 7)
theorem t85148_ok : checkTreeNode 11 72 10 [1,0,3,8,5,7,9,0,2,4] [] [] t85148 = true := by
  decide +kernel
def t85147 : CertTree := (.conflictDup 1 3 4 6)
theorem t85147_ok : checkTreeNode 11 72 10 [1,9,3,8,5,7,0,0,2,4] [] [] t85147 = true := by
  decide +kernel
def t85146 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85146_ok : checkTreeNode 11 72 10 [1,0,3,8,5,7,0,0,2,4] [9] [] t85146 = true := by
  decide +kernel
def t85145 : CertTree := (.conflictDup 2 5 7 10)
theorem t85145_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,8,9,2,4] [] [] t85145 = true := by
  decide +kernel
def t85144 : CertTree := (.advance 2 4 t124008)
theorem t85144_ok : checkTreeNode 11 72 10 [1,0,3,7,5,9,8,0,2,4] [] [] t85144 = true := by
  dsimp only [t85144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124008_ok]
  decide +kernel
def t85143 : CertTree := (.conflictDup 1 3 3 5)
theorem t85143_ok : checkTreeNode 11 72 10 [1,9,3,7,5,0,8,0,2,4] [] [] t85143 = true := by
  decide +kernel
def t85142 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85142_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,8,0,2,4] [9] [] t85142 = true := by
  decide +kernel
def t85141 : CertTree := (.conflictDup 2 5 7 10)
theorem t85141_ok : checkTreeNode 11 72 10 [1,0,3,7,5,8,0,9,2,4] [] [] t85141 = true := by
  decide +kernel
def t85140 : CertTree := (.advance 2 4 t124007)
theorem t85140_ok : checkTreeNode 11 72 10 [1,0,3,7,5,8,9,0,2,4] [] [] t85140 = true := by
  dsimp only [t85140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124007_ok]
  decide +kernel
def t85139 : CertTree := (.conflictDup 0 3 4 6)
theorem t85139_ok : checkTreeNode 11 72 10 [1,9,3,7,5,8,0,0,2,4] [] [] t85139 = true := by
  decide +kernel
def t85138 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85138_ok : checkTreeNode 11 72 10 [1,0,3,7,5,8,0,0,2,4] [9] [] t85138 = true := by
  decide +kernel
def t85137 : CertTree := (.conflictDup 0 3 7 9)
theorem t85137_ok : checkTreeNode 11 72 10 [1,7,3,0,5,0,0,9,2,4] [] [] t85137 = true := by
  decide +kernel
def t85136 : CertTree := (.advance 1 3 t124006)
theorem t85136_ok : checkTreeNode 11 72 10 [1,7,3,0,5,0,9,0,2,4] [] [] t85136 = true := by
  dsimp only [t85136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124006_ok]
  decide +kernel
def t85135 : CertTree := (.advance 1 3 t124005)
theorem t85135_ok : checkTreeNode 11 72 10 [1,7,3,0,5,9,0,0,2,4] [] [] t85135 = true := by
  dsimp only [t85135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124005_ok]
  decide +kernel
def t85134 : CertTree := (.dual 10001 [(1429,p 0x5533c63143188),(1428,p 0x99e318c),(2857,p 0x1e318c)] [])
theorem t85134_ok : checkTreeNode 11 72 10 [1,7,3,9,5,0,0,0,2,4] [] [] t85134 = true := by
  decide +kernel
def t85133 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t85133_ok : checkTreeNode 11 72 10 [1,7,3,0,5,0,0,0,2,4] [9] [] t85133 = true := by
  decide +kernel
def t85132 : CertTree := (.branch false t124000 [(1,t124001),(4,t124002),(5,t124003),(6,t124004)])
theorem t85132_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,0,7,2,4] [] [] t85132 = true := by
  dsimp only [t85132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124000_ok,t124001_ok,t124002_ok,t124003_ok,t124004_ok]
  decide +kernel
def t85131 : CertTree := (.branch false t123996 [(1,t123997),(4,t123998),(5,t123999)])
theorem t85131_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,7,9,2,4] [] [] t85131 = true := by
  dsimp only [t85131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123996_ok,t123997_ok,t123998_ok,t123999_ok]
  decide +kernel
def t85130 : CertTree := (.branch false t123992 [(1,t123993),(4,t123994),(7,t123995)])
theorem t85130_ok : checkTreeNode 11 72 10 [1,0,3,5,0,9,7,0,2,4] [] [] t85130 = true := by
  dsimp only [t85130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123992_ok,t123993_ok,t123994_ok,t123995_ok]
  decide +kernel
def t85129 : CertTree := (.branch false t123988 [(1,t123989),(5,t123990),(7,t123991)])
theorem t85129_ok : checkTreeNode 11 72 10 [1,0,3,5,9,0,7,0,2,4] [] [] t85129 = true := by
  dsimp only [t85129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123988_ok,t123989_ok,t123990_ok,t123991_ok]
  decide +kernel
def t85128 : CertTree := (.dual 5 [(1,p 0xa92838f2c52902946),(2,p 0x1a294a),(1,p 0x318c)] [])
theorem t85128_ok : checkTreeNode 11 72 10 [1,9,3,5,0,0,7,0,2,4] [] [] t85128 = true := by
  decide +kernel
def t85127 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t85127_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,7,0,2,4] [9] [] t85127 = true := by
  decide +kernel
def t85126 : CertTree := (.branch false t123984 [(1,t123985),(4,t123986),(6,t123987)])
theorem t85126_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,0,9,2,4] [] [] t85126 = true := by
  dsimp only [t85126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123984_ok,t123985_ok,t123986_ok,t123987_ok]
  decide +kernel
def t85125 : CertTree := (.branch false t123980 [(1,t123981),(4,t123982),(7,t123983)])
theorem t85125_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,9,0,2,4] [] [] t85125 = true := by
  dsimp only [t85125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123980_ok,t123981_ok,t123982_ok,t123983_ok]
  decide +kernel
def t85124 : CertTree := (.branch false t123976 [(1,t123977),(6,t123978),(7,t123979)])
theorem t85124_ok : checkTreeNode 11 72 10 [1,0,3,5,9,7,0,0,2,4] [] [] t85124 = true := by
  dsimp only [t85124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123976_ok,t123977_ok,t123978_ok,t123979_ok]
  decide +kernel
def t85123 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t85123_ok : checkTreeNode 11 72 10 [1,9,3,5,0,7,0,0,2,4] [] [] t85123 = true := by
  decide +kernel
def t85122 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85122_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,0,0,2,4] [9] [] t85122 = true := by
  decide +kernel
def t85121 : CertTree := (.conflictDup 2 5 7 10)
theorem t85121_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,0,9,2,4] [] [] t85121 = true := by
  decide +kernel
def t85120 : CertTree := (.branch false t123972 [(1,t123973),(5,t123974),(7,t123975)])
theorem t85120_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,9,0,2,4] [] [] t85120 = true := by
  dsimp only [t85120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123972_ok,t123973_ok,t123974_ok,t123975_ok]
  decide +kernel
def t85119 : CertTree := (.branch false t123968 [(1,t123969),(6,t123970),(7,t123971)])
theorem t85119_ok : checkTreeNode 11 72 10 [1,0,3,5,7,9,0,0,2,4] [] [] t85119 = true := by
  dsimp only [t85119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123968_ok,t123969_ok,t123970_ok,t123971_ok]
  decide +kernel
def t85118 : CertTree := (.conflictDup 1 3 3 5)
theorem t85118_ok : checkTreeNode 11 72 10 [1,9,3,5,7,0,0,0,2,4] [] [] t85118 = true := by
  decide +kernel
def t85117 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t85117_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,0,0,2,4] [9] [] t85117 = true := by
  decide +kernel
def t50948 : CertTree := (.conflictDup 5 7 7 10)
theorem t50948_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,8,7,2,4] [] [] t50948 = true := by
  decide +kernel
def t50947 : CertTree := (.conflictDup 4 6 7 10)
theorem t50947_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,0,7,2,4] [] [] t50947 = true := by
  decide +kernel
def t50946 : CertTree := (.advance 7 9 t85200)
theorem t50946_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,0,7,2,4] [] [] t50946 = true := by
  dsimp only [t50946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85200_ok]
  decide +kernel
def t50945 : CertTree := (.conflictDup 0 2 7 9)
theorem t50945_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,0,7,2,4] [] [] t50945 = true := by
  decide +kernel
def t50944 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t50944_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,0,7,2,4] [8] [] t50944 = true := by
  decide +kernel
def t50943 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t50943_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,7,8,2,4] [] [] t50943 = true := by
  decide +kernel
def t50942 : CertTree := (.branch false t85196 [(1,t85197),(3,t85198),(7,t85199)])
theorem t50942_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,7,0,2,4] [] [] t50942 = true := by
  dsimp only [t50942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85196_ok,t85197_ok,t85198_ok,t85199_ok]
  decide +kernel
def t50941 : CertTree := (.branch false t85192 [(1,t85193),(4,t85194),(7,t85195)])
theorem t50941_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,7,0,2,4] [] [] t50941 = true := by
  dsimp only [t50941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85192_ok,t85193_ok,t85194_ok,t85195_ok]
  decide +kernel
def t50940 : CertTree := (.conflictDup 0 3 5 7)
theorem t50940_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,7,0,2,4] [] [] t50940 = true := by
  decide +kernel
def t50939 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t50939_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,7,0,2,4] [8] [] t50939 = true := by
  decide +kernel
def t50938 : CertTree := (.branch false t85188 [(1,t85189),(3,t85190),(6,t85191)])
theorem t50938_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,8,2,4] [] [] t50938 = true := by
  dsimp only [t50938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85188_ok,t85189_ok,t85190_ok,t85191_ok]
  decide +kernel
def t50937 : CertTree := (.branch false t85184 [(1,t85185),(3,t85186),(7,t85187)])
theorem t50937_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,8,0,2,4] [] [] t50937 = true := by
  dsimp only [t50937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85184_ok,t85185_ok,t85186_ok,t85187_ok]
  decide +kernel
def t50936 : CertTree := (.branch false t85180 [(1,t85181),(6,t85182),(7,t85183)])
theorem t50936_ok : checkTreeNode 11 72 9 [1,0,3,8,7,5,0,0,2,4] [] [] t50936 = true := by
  dsimp only [t50936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85180_ok,t85181_ok,t85182_ok,t85183_ok]
  decide +kernel
def t50935 : CertTree := (.conflictDup 0 3 4 6)
theorem t50935_ok : checkTreeNode 11 72 9 [1,8,3,0,7,5,0,0,2,4] [] [] t50935 = true := by
  decide +kernel
def t50934 : CertTree := (.dual 20 [(2,p 0x55520e60e728d1483122082),(1,p 0x54f1ce60e728b14830e1882),(1,p 0xa9e39cc14840e1882)] [])
theorem t50934_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,0,2,4] [8] [] t50934 = true := by
  decide +kernel
def t50933 : CertTree := (.conflictDup 2 4 7 9)
theorem t50933_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,0,8,2,4] [] [] t50933 = true := by
  decide +kernel
def t50932 : CertTree := (.branch false t85176 [(1,t85177),(4,t85178),(7,t85179)])
theorem t50932_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,8,0,2,4] [] [] t50932 = true := by
  dsimp only [t50932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85176_ok,t85177_ok,t85178_ok,t85179_ok]
  decide +kernel
def t50931 : CertTree := (.branch false t85172 [(1,t85173),(6,t85174),(7,t85175)])
theorem t50931_ok : checkTreeNode 11 72 9 [1,0,3,7,8,5,0,0,2,4] [] [] t50931 = true := by
  dsimp only [t50931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85172_ok,t85173_ok,t85174_ok,t85175_ok]
  decide +kernel
def t50930 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t50930_ok : checkTreeNode 11 72 9 [1,8,3,7,0,5,0,0,2,4] [] [] t50930 = true := by
  decide +kernel
def t50929 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50929_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,0,0,2,4] [8] [] t50929 = true := by
  decide +kernel
def t50928 : CertTree := (.advance 7 9 t85171)
theorem t50928_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,8,7,2,4] [] [] t50928 = true := by
  dsimp only [t50928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85171_ok]
  decide +kernel
def t50927 : CertTree := (.conflictDup 4 6 7 10)
theorem t50927_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,0,7,2,4] [] [] t50927 = true := by
  decide +kernel
def t50926 : CertTree := (.conflictDup 3 5 7 10)
theorem t50926_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,0,7,2,4] [] [] t50926 = true := by
  decide +kernel
def t50925 : CertTree := (.conflictDup 0 2 7 9)
theorem t50925_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,0,7,2,4] [] [] t50925 = true := by
  decide +kernel
def t50924 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t50924_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,0,7,2,4] [8] [] t50924 = true := by
  decide +kernel
def t50923 : CertTree := (.branch false t85167 [(1,t85168),(3,t85169),(5,t85170)])
theorem t50923_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,7,8,2,4] [] [] t50923 = true := by
  dsimp only [t50923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85167_ok,t85168_ok,t85169_ok,t85170_ok]
  decide +kernel
def t50922 : CertTree := (.branch false t85163 [(1,t85164),(3,t85165),(7,t85166)])
theorem t50922_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,7,0,2,4] [] [] t50922 = true := by
  dsimp only [t50922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85163_ok,t85164_ok,t85165_ok,t85166_ok]
  decide +kernel
def t50921 : CertTree := (.branch false t85159 [(1,t85160),(5,t85161),(7,t85162)])
theorem t50921_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,7,0,2,4] [] [] t50921 = true := by
  dsimp only [t50921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85159_ok,t85160_ok,t85161_ok,t85162_ok]
  decide +kernel
def t50920 : CertTree := (.advance 0 2 t85158)
theorem t50920_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,7,0,2,4] [] [] t50920 = true := by
  dsimp only [t50920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85158_ok]
  decide +kernel
def t50919 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t50919_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,7,0,2,4] [8] [] t50919 = true := by
  decide +kernel
def t50918 : CertTree := (.branch false t85154 [(1,t85155),(3,t85156),(6,t85157)])
theorem t50918_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,8,2,4] [] [] t50918 = true := by
  dsimp only [t50918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85154_ok,t85155_ok,t85156_ok,t85157_ok]
  decide +kernel
def t50917 : CertTree := (.branch false t85150 [(1,t85151),(3,t85152),(7,t85153)])
theorem t50917_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,8,0,2,4] [] [] t50917 = true := by
  dsimp only [t50917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85150_ok,t85151_ok,t85152_ok,t85153_ok]
  decide +kernel
def t50916 : CertTree := (.branch false t85146 [(1,t85147),(6,t85148),(7,t85149)])
theorem t50916_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,0,0,2,4] [] [] t50916 = true := by
  dsimp only [t50916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85146_ok,t85147_ok,t85148_ok,t85149_ok]
  decide +kernel
def t50915 : CertTree := (.conflictDup 0 3 4 6)
theorem t50915_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,0,0,2,4] [] [] t50915 = true := by
  decide +kernel
def t50914 : CertTree := (.dual 20 [(2,p 0x55520e60e728d1483122082),(1,p 0x54f1ce60e728b14830e1882),(1,p 0xa9e39cc14840e1882)] [])
theorem t50914_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,0,2,4] [8] [] t50914 = true := by
  decide +kernel
def t50913 : CertTree := (.conflictDup 2 4 7 9)
theorem t50913_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,0,8,2,4] [] [] t50913 = true := by
  decide +kernel
def t50912 : CertTree := (.branch false t85142 [(1,t85143),(5,t85144),(7,t85145)])
theorem t50912_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,8,0,2,4] [] [] t50912 = true := by
  dsimp only [t50912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85142_ok,t85143_ok,t85144_ok,t85145_ok]
  decide +kernel
def t50911 : CertTree := (.branch false t85138 [(1,t85139),(6,t85140),(7,t85141)])
theorem t50911_ok : checkTreeNode 11 72 9 [1,0,3,7,5,8,0,0,2,4] [] [] t50911 = true := by
  dsimp only [t50911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85138_ok,t85139_ok,t85140_ok,t85141_ok]
  decide +kernel
def t50910 : CertTree := (.conflictDup 0 3 3 5)
theorem t50910_ok : checkTreeNode 11 72 9 [1,8,3,7,5,0,0,0,2,4] [] [] t50910 = true := by
  decide +kernel
def t50909 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t50909_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,0,0,2,4] [8] [] t50909 = true := by
  decide +kernel
def t50908 : CertTree := (.branch false t85133 [(3,t85134),(5,t85135),(6,t85136),(7,t85137)])
theorem t50908_ok : checkTreeNode 11 72 9 [1,7,3,0,5,0,0,0,2,4] [] [] t50908 = true := by
  dsimp only [t50908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85133_ok,t85134_ok,t85135_ok,t85136_ok,t85137_ok]
  decide +kernel
def t50907 : CertTree := (.advance 7 9 t85132)
theorem t50907_ok : checkTreeNode 11 72 9 [1,0,3,5,0,0,0,7,2,4] [] [] t50907 = true := by
  dsimp only [t50907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85132_ok]
  decide +kernel
def t50906 : CertTree := (.branch false t85127 [(1,t85128),(4,t85129),(5,t85130),(7,t85131)])
theorem t50906_ok : checkTreeNode 11 72 9 [1,0,3,5,0,0,7,0,2,4] [] [] t50906 = true := by
  dsimp only [t50906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85127_ok,t85128_ok,t85129_ok,t85130_ok,t85131_ok]
  decide +kernel
def t50905 : CertTree := (.branch false t85122 [(1,t85123),(4,t85124),(6,t85125),(7,t85126)])
theorem t50905_ok : checkTreeNode 11 72 9 [1,0,3,5,0,7,0,0,2,4] [] [] t50905 = true := by
  dsimp only [t50905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85122_ok,t85123_ok,t85124_ok,t85125_ok,t85126_ok]
  decide +kernel
def t50904 : CertTree := (.branch false t85117 [(1,t85118),(5,t85119),(6,t85120),(7,t85121)])
theorem t50904_ok : checkTreeNode 11 72 9 [1,0,3,5,7,0,0,0,2,4] [] [] t50904 = true := by
  dsimp only [t50904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85117_ok,t85118_ok,t85119_ok,t85120_ok,t85121_ok]
  decide +kernel
def t26121 : CertTree := (.branch false t50944 [(1,t50945),(3,t50946),(4,t50947),(6,t50948)])
theorem t26121_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,7,2,4] [] [] t26121 = true := by
  dsimp only [t26121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50944_ok,t50945_ok,t50946_ok,t50947_ok,t50948_ok]
  decide +kernel
def t26120 : CertTree := (.branch false t50939 [(1,t50940),(3,t50941),(4,t50942),(7,t50943)])
theorem t26120_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,7,0,2,4] [] [] t26120 = true := by
  dsimp only [t26120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50939_ok,t50940_ok,t50941_ok,t50942_ok,t50943_ok]
  decide +kernel
def t26119 : CertTree := (.branch false t50934 [(1,t50935),(3,t50936),(6,t50937),(7,t50938)])
theorem t26119_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,0,0,2,4] [] [] t26119 = true := by
  dsimp only [t26119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50934_ok,t50935_ok,t50936_ok,t50937_ok,t50938_ok]
  decide +kernel
def t26118 : CertTree := (.branch false t50929 [(1,t50930),(4,t50931),(6,t50932),(7,t50933)])
theorem t26118_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,0,0,2,4] [] [] t26118 = true := by
  dsimp only [t26118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50929_ok,t50930_ok,t50931_ok,t50932_ok,t50933_ok]
  decide +kernel
def t26117 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t26117_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,0,0,2,4] [] [] t26117 = true := by
  decide +kernel
def t26116 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t26116_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,0,2,4] [7] [] t26116 = true := by
  decide +kernel
def t26115 : CertTree := (.branch false t50924 [(1,t50925),(3,t50926),(5,t50927),(6,t50928)])
theorem t26115_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,7,2,4] [] [] t26115 = true := by
  dsimp only [t26115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50924_ok,t50925_ok,t50926_ok,t50927_ok,t50928_ok]
  decide +kernel
def t26114 : CertTree := (.branch false t50919 [(1,t50920),(3,t50921),(5,t50922),(7,t50923)])
theorem t26114_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,7,0,2,4] [] [] t26114 = true := by
  dsimp only [t26114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50919_ok,t50920_ok,t50921_ok,t50922_ok,t50923_ok]
  decide +kernel
def t26113 : CertTree := (.branch false t50914 [(1,t50915),(3,t50916),(6,t50917),(7,t50918)])
theorem t26113_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,0,0,2,4] [] [] t26113 = true := by
  dsimp only [t26113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50914_ok,t50915_ok,t50916_ok,t50917_ok,t50918_ok]
  decide +kernel
def t26112 : CertTree := (.branch false t50909 [(1,t50910),(5,t50911),(6,t50912),(7,t50913)])
theorem t26112_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,0,0,2,4] [] [] t26112 = true := by
  dsimp only [t26112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50909_ok,t50910_ok,t50911_ok,t50912_ok,t50913_ok]
  decide +kernel
def t26111 : CertTree := (.advance 0 2 t50908)
theorem t26111_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,0,0,2,4] [] [] t26111 = true := by
  dsimp only [t26111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50908_ok]
  decide +kernel
def t26110 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t26110_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,0,2,4] [7] [] t26110 = true := by
  decide +kernel
def t26109 : CertTree := (.advance 2 4 t50907)
theorem t26109_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,0,7,2,4] [] [] t26109 = true := by
  dsimp only [t26109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50907_ok]
  decide +kernel
def t26108 : CertTree := (.advance 2 4 t50906)
theorem t26108_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,7,0,2,4] [] [] t26108 = true := by
  dsimp only [t26108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50906_ok]
  decide +kernel
def t26107 : CertTree := (.advance 2 4 t50905)
theorem t26107_ok : checkTreeNode 11 72 8 [1,0,3,5,0,7,0,0,2,4] [] [] t26107 = true := by
  dsimp only [t26107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50905_ok]
  decide +kernel
def t26106 : CertTree := (.advance 2 4 t50904)
theorem t26106_ok : checkTreeNode 11 72 8 [1,0,3,5,7,0,0,0,2,4] [] [] t26106 = true := by
  dsimp only [t26106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50904_ok]
  decide +kernel
def t26105 : CertTree := (.conflictDup 0 2 2 4)
theorem t26105_ok : checkTreeNode 11 72 8 [1,7,3,5,0,0,0,0,2,4] [] [] t26105 = true := by
  decide +kernel
def t26104 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t26104_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,0,0,2,4] [7] [] t26104 = true := by
  decide +kernel
def t10642 : CertTree := (.branch false t26116 [(1,t26117),(3,t26118),(4,t26119),(6,t26120),(7,t26121)])
theorem t10642_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,0,2,4] [] [] t10642 = true := by
  dsimp only [t10642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26116_ok,t26117_ok,t26118_ok,t26119_ok,t26120_ok,t26121_ok]
  decide +kernel
def t10641 : CertTree := (.branch false t26110 [(1,t26111),(3,t26112),(5,t26113),(6,t26114),(7,t26115)])
theorem t10641_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,0,2,4] [] [] t10641 = true := by
  dsimp only [t10641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26110_ok,t26111_ok,t26112_ok,t26113_ok,t26114_ok,t26115_ok]
  decide +kernel
def t10640 : CertTree := (.branch false t26104 [(1,t26105),(4,t26106),(5,t26107),(6,t26108),(7,t26109)])
theorem t10640_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,0,0,2,4] [] [] t10640 = true := by
  dsimp only [t10640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26104_ok,t26105_ok,t26106_ok,t26107_ok,t26108_ok,t26109_ok]
  decide +kernel
def t3351 : CertTree := (.advance 8 10 t10642)
theorem t3351_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,0,0,2,4] [] [] t3351 = true := by
  dsimp only [t3351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10642_ok]
  decide +kernel
def t3350 : CertTree := (.advance 8 10 t10641)
theorem t3350_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,0,0,2,4] [] [] t3350 = true := by
  dsimp only [t3350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10641_ok]
  decide +kernel
def t3349 : CertTree := (.advance 8 10 t10640)
theorem t3349_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,0,0,2,4] [] [] t3349 = true := by
  dsimp only [t3349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10640_ok]
  decide +kernel
end Pure11L72
