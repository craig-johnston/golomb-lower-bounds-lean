import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208207 : CertTree := (.conflictDup 3 5 8 11)
theorem t208207_ok : checkTreeNode 12 85 16 [1,2,7,15,6,8,11,13,5,12,4] [] [] t208207 = true := by
  decide +kernel
def t208206 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208206_ok : checkTreeNode 12 85 16 [1,2,7,0,6,8,11,13,5,12,4] [15] [] t208206 = true := by
  decide +kernel
def t201814 : CertTree := (.branch false t208206 [(3,t208207)])
theorem t201814_ok : checkTreeNode 12 85 15 [1,2,7,0,6,8,11,13,5,12,4] [] [] t201814 = true := by
  dsimp only [t201814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208206_ok,t208207_ok]
  decide +kernel
def t187153 : CertTree := (.conflictDup 5 7 7 9)
theorem t187153_ok : checkTreeNode 12 85 14 [1,2,0,9,6,8,10,13,5,7,4] [] [] t187153 = true := by
  decide +kernel
def t187152 : CertTree := (.conflictDup 0 3 8 11)
theorem t187152_ok : checkTreeNode 12 85 14 [1,2,13,9,6,8,10,0,5,7,4] [] [] t187152 = true := by
  decide +kernel
def t187151 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187151_ok : checkTreeNode 12 85 14 [1,2,0,9,6,8,10,0,5,7,4] [13] [] t187151 = true := by
  decide +kernel
def t187150 : CertTree := (.conflictDup 5 7 7 10)
theorem t187150_ok : checkTreeNode 12 85 14 [1,2,0,8,6,13,9,10,5,7,4] [] [] t187150 = true := by
  decide +kernel
def t187149 : CertTree := (.conflictDup 0 3 8 11)
theorem t187149_ok : checkTreeNode 12 85 14 [1,2,13,8,6,0,9,10,5,7,4] [] [] t187149 = true := by
  decide +kernel
def t187148 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187148_ok : checkTreeNode 12 85 14 [1,2,0,8,6,0,9,10,5,7,4] [13] [] t187148 = true := by
  decide +kernel
def t187147 : CertTree := (.conflictDup 4 7 7 10)
theorem t187147_ok : checkTreeNode 12 85 14 [1,2,0,8,6,9,10,13,5,7,4] [] [] t187147 = true := by
  decide +kernel
def t187146 : CertTree := (.conflictDup 0 3 8 11)
theorem t187146_ok : checkTreeNode 12 85 14 [1,2,13,8,6,9,10,0,5,7,4] [] [] t187146 = true := by
  decide +kernel
def t187145 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187145_ok : checkTreeNode 12 85 14 [1,2,0,8,6,9,10,0,5,7,4] [13] [] t187145 = true := by
  decide +kernel
def t187144 : CertTree := (.conflictDup 7 9 9 11)
theorem t187144_ok : checkTreeNode 12 85 14 [1,2,8,0,6,9,7,12,5,13,4] [] [] t187144 = true := by
  decide +kernel
def t187143 : CertTree := (.conflictDup 0 4 6 9)
theorem t187143_ok : checkTreeNode 12 85 14 [1,2,8,13,6,9,7,12,5,0,4] [] [] t187143 = true := by
  decide +kernel
def t187142 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t187142_ok : checkTreeNode 12 85 14 [1,2,8,0,6,9,7,12,5,0,4] [13] [] t187142 = true := by
  decide +kernel
def t187141 : CertTree := (.advance 4 6 t201814)
theorem t187141_ok : checkTreeNode 12 85 14 [1,2,7,0,6,8,11,13,5,12,4] [] [] t187141 = true := by
  dsimp only [t187141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201814_ok]
  decide +kernel
def t187140 : CertTree := (.conflictDup 3 5 5 7)
theorem t187140_ok : checkTreeNode 12 85 14 [1,2,7,13,6,8,11,0,5,12,4] [] [] t187140 = true := by
  decide +kernel
def t187139 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t187139_ok : checkTreeNode 12 85 14 [1,2,7,0,6,8,11,0,5,12,4] [13] [] t187139 = true := by
  decide +kernel
def t159234 : CertTree := (.branch false t187151 [(2,t187152),(7,t187153)])
theorem t159234_ok : checkTreeNode 12 85 13 [1,2,0,9,6,8,10,0,5,7,4] [] [] t159234 = true := by
  dsimp only [t159234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187151_ok,t187152_ok,t187153_ok]
  decide +kernel
def t159233 : CertTree := (.branch false t187148 [(2,t187149),(5,t187150)])
theorem t159233_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,9,10,5,7,4] [] [] t159233 = true := by
  dsimp only [t159233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187148_ok,t187149_ok,t187150_ok]
  decide +kernel
def t159232 : CertTree := (.branch false t187145 [(2,t187146),(7,t187147)])
theorem t159232_ok : checkTreeNode 12 85 13 [1,2,0,8,6,9,10,0,5,7,4] [] [] t159232 = true := by
  dsimp only [t159232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187145_ok,t187146_ok,t187147_ok]
  decide +kernel
def t159231 : CertTree := (.conflictDup 5 7 9 11)
theorem t159231_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,7,0,5,12,4] [] [] t159231 = true := by
  decide +kernel
def t159230 : CertTree := (.branch false t187142 [(3,t187143),(9,t187144)])
theorem t159230_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,7,12,5,0,4] [] [] t159230 = true := by
  dsimp only [t159230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187142_ok,t187143_ok,t187144_ok]
  decide +kernel
def t159229 : CertTree := (.conflictDup 1 4 4 7)
theorem t159229_ok : checkTreeNode 12 85 13 [1,2,8,12,6,9,7,0,5,0,4] [] [] t159229 = true := by
  decide +kernel
def t159228 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159228_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,7,0,5,0,4] [12] [] t159228 = true := by
  decide +kernel
def t159227 : CertTree := (.conflictDup 5 7 9 11)
theorem t159227_ok : checkTreeNode 12 85 13 [1,2,8,0,6,7,9,0,5,12,4] [] [] t159227 = true := by
  decide +kernel
def t159226 : CertTree := (.dual 9999 [(769,p 0x172d4916a40a51c78c41862083102),(4616,p 0x5294)] [])
theorem t159226_ok : checkTreeNode 12 85 13 [1,2,8,0,6,7,9,12,5,0,4] [] [] t159226 = true := by
  decide +kernel
def t159225 : CertTree := (.conflictDup 1 4 4 7)
theorem t159225_ok : checkTreeNode 12 85 13 [1,2,8,12,6,7,9,0,5,0,4] [] [] t159225 = true := by
  decide +kernel
def t159224 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159224_ok : checkTreeNode 12 85 13 [1,2,8,0,6,7,9,0,5,0,4] [12] [] t159224 = true := by
  decide +kernel
def t159223 : CertTree := (.conflictDup 6 8 8 11)
theorem t159223_ok : checkTreeNode 12 85 13 [1,2,7,0,6,0,8,12,5,11,4] [] [] t159223 = true := by
  decide +kernel
def t159222 : CertTree := (.conflictDup 5 7 8 11)
theorem t159222_ok : checkTreeNode 12 85 13 [1,2,7,0,6,12,8,0,5,11,4] [] [] t159222 = true := by
  decide +kernel
def t159221 : CertTree := (.dual 20 [(1,p 0x5ca41c89062873103186),(1,p 0x2e4a0e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t159221_ok : checkTreeNode 12 85 13 [1,2,7,12,6,0,8,0,5,11,4] [] [] t159221 = true := by
  decide +kernel
def t159220 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159220_ok : checkTreeNode 12 85 13 [1,2,7,0,6,0,8,0,5,11,4] [12] [] t159220 = true := by
  decide +kernel
def t159219 : CertTree := (.conflictDup 4 6 8 10)
theorem t159219_ok : checkTreeNode 12 85 13 [1,2,7,0,6,11,8,0,5,12,4] [] [] t159219 = true := by
  decide +kernel
def t159218 : CertTree := (.conflictDup 4 6 7 9)
theorem t159218_ok : checkTreeNode 12 85 13 [1,2,7,0,6,11,8,12,5,0,4] [] [] t159218 = true := by
  decide +kernel
def t159217 : CertTree := (.conflictDup 2 4 5 7)
theorem t159217_ok : checkTreeNode 12 85 13 [1,2,7,12,6,11,8,0,5,0,4] [] [] t159217 = true := by
  decide +kernel
def t159216 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159216_ok : checkTreeNode 12 85 13 [1,2,7,0,6,11,8,0,5,0,4] [12] [] t159216 = true := by
  decide +kernel
def t159215 : CertTree := (.branch false t187139 [(3,t187140),(7,t187141)])
theorem t159215_ok : checkTreeNode 12 85 13 [1,2,7,0,6,8,11,0,5,12,4] [] [] t159215 = true := by
  dsimp only [t159215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187139_ok,t187140_ok,t187141_ok]
  decide +kernel
def t159214 : CertTree := (.dual 9 [(1,p 0xb96a48a52068a41852082902)] [])
theorem t159214_ok : checkTreeNode 12 85 13 [1,2,7,0,6,8,11,12,5,0,4] [] [] t159214 = true := by
  decide +kernel
def t159213 : CertTree := (.conflictDup 2 4 5 7)
theorem t159213_ok : checkTreeNode 12 85 13 [1,2,7,12,6,8,11,0,5,0,4] [] [] t159213 = true := by
  decide +kernel
def t159212 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159212_ok : checkTreeNode 12 85 13 [1,2,7,0,6,8,11,0,5,0,4] [12] [] t159212 = true := by
  decide +kernel
def t120301 : CertTree := (.advance 8 10 t159234)
theorem t120301_ok : checkTreeNode 12 85 12 [1,2,0,9,6,8,10,0,5,7,4] [] [] t120301 = true := by
  dsimp only [t120301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159234_ok]
  decide +kernel
def t120300 : CertTree := (.advance 8 10 t159233)
theorem t120300_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,9,10,5,7,4] [] [] t120300 = true := by
  dsimp only [t120300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159233_ok]
  decide +kernel
def t120299 : CertTree := (.advance 8 10 t159232)
theorem t120299_ok : checkTreeNode 12 85 12 [1,2,0,8,6,9,10,0,5,7,4] [] [] t120299 = true := by
  dsimp only [t120299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159232_ok]
  decide +kernel
def t120298 : CertTree := (.branch false t159228 [(3,t159229),(7,t159230),(9,t159231)])
theorem t120298_ok : checkTreeNode 12 85 12 [1,2,8,0,6,9,7,0,5,0,4] [] [] t120298 = true := by
  dsimp only [t120298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159228_ok,t159229_ok,t159230_ok,t159231_ok]
  decide +kernel
def t120297 : CertTree := (.branch false t159224 [(3,t159225),(7,t159226),(9,t159227)])
theorem t120297_ok : checkTreeNode 12 85 12 [1,2,8,0,6,7,9,0,5,0,4] [] [] t120297 = true := by
  dsimp only [t120297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159224_ok,t159225_ok,t159226_ok,t159227_ok]
  decide +kernel
def t120296 : CertTree := (.branch false t159220 [(3,t159221),(5,t159222),(7,t159223)])
theorem t120296_ok : checkTreeNode 12 85 12 [1,2,7,0,6,0,8,0,5,11,4] [] [] t120296 = true := by
  dsimp only [t120296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159220_ok,t159221_ok,t159222_ok,t159223_ok]
  decide +kernel
def t120295 : CertTree := (.dual 8 [(1,p 0x5cb524529044731458a41852082902),(3,p 0xa528318c)] [])
theorem t120295_ok : checkTreeNode 12 85 12 [1,2,7,0,6,0,8,11,5,0,4] [] [] t120295 = true := by
  decide +kernel
def t120294 : CertTree := (.branch false t159216 [(3,t159217),(7,t159218),(9,t159219)])
theorem t120294_ok : checkTreeNode 12 85 12 [1,2,7,0,6,11,8,0,5,0,4] [] [] t120294 = true := by
  dsimp only [t120294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159216_ok,t159217_ok,t159218_ok,t159219_ok]
  decide +kernel
def t120293 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t120293_ok : checkTreeNode 12 85 12 [1,2,7,11,6,0,8,0,5,0,4] [] [] t120293 = true := by
  decide +kernel
def t120292 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t120292_ok : checkTreeNode 12 85 12 [1,2,7,0,6,0,8,0,5,0,4] [11] [] t120292 = true := by
  decide +kernel
def t120291 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t120291_ok : checkTreeNode 12 85 12 [1,2,7,0,6,8,0,0,5,11,4] [] [] t120291 = true := by
  decide +kernel
def t120290 : CertTree := (.dual 9998 [(833,p 0xb96a48b520990730739468a41852082902),(2500,p 0x16a50739c2108)] [])
theorem t120290_ok : checkTreeNode 12 85 12 [1,2,7,0,6,8,0,11,5,0,4] [] [] t120290 = true := by
  decide +kernel
def t120289 : CertTree := (.branch false t159212 [(3,t159213),(7,t159214),(9,t159215)])
theorem t120289_ok : checkTreeNode 12 85 12 [1,2,7,0,6,8,11,0,5,0,4] [] [] t120289 = true := by
  dsimp only [t120289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159212_ok,t159213_ok,t159214_ok,t159215_ok]
  decide +kernel
def t120288 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t120288_ok : checkTreeNode 12 85 12 [1,2,7,11,6,8,0,0,5,0,4] [] [] t120288 = true := by
  decide +kernel
def t120287 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t120287_ok : checkTreeNode 12 85 12 [1,2,7,0,6,8,0,0,5,0,4] [11] [] t120287 = true := by
  decide +kernel
def t83137 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t83137_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,10,8,5,7,4] [] [] t83137 = true := by
  decide +kernel
def t83136 : CertTree := (.conflictDup 4 6 8 11)
theorem t83136_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,0,8,5,7,4] [] [] t83136 = true := by
  decide +kernel
def t83135 : CertTree := (.conflictDup 1 3 8 10)
theorem t83135_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,0,8,5,7,4] [] [] t83135 = true := by
  decide +kernel
def t83134 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83134_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,0,8,5,7,4] [10] [] t83134 = true := by
  decide +kernel
def t83133 : CertTree := (.conflictDup 4 6 7 9)
theorem t83133_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,10,5,7,4] [] [] t83133 = true := by
  decide +kernel
def t83132 : CertTree := (.conflictDup 3 5 8 11)
theorem t83132_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,8,0,5,7,4] [] [] t83132 = true := by
  decide +kernel
def t83131 : CertTree := (.conflictDup 1 3 8 10)
theorem t83131_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,8,0,5,7,4] [] [] t83131 = true := by
  decide +kernel
def t83130 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83130_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,0,5,7,4] [10] [] t83130 = true := by
  decide +kernel
def t83129 : CertTree := (.conflictDup 3 5 7 9)
theorem t83129_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,8,10,5,7,4] [] [] t83129 = true := by
  decide +kernel
def t83128 : CertTree := (.conflictDup 4 6 8 11)
theorem t83128_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,8,0,5,7,4] [] [] t83128 = true := by
  decide +kernel
def t83127 : CertTree := (.conflictDup 1 3 8 10)
theorem t83127_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,8,0,5,7,4] [] [] t83127 = true := by
  decide +kernel
def t83126 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83126_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,8,0,5,7,4] [10] [] t83126 = true := by
  decide +kernel
def t83125 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t83125_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,9,10,5,7,4] [] [] t83125 = true := by
  decide +kernel
def t83124 : CertTree := (.conflictDup 3 5 8 11)
theorem t83124_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,9,0,5,7,4] [] [] t83124 = true := by
  decide +kernel
def t83123 : CertTree := (.conflictDup 1 3 8 10)
theorem t83123_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,9,0,5,7,4] [] [] t83123 = true := by
  decide +kernel
def t83122 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83122_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,9,0,5,7,4] [10] [] t83122 = true := by
  decide +kernel
def t83121 : CertTree := (.conflictDup 3 5 7 9)
theorem t83121_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,10,5,7,4] [] [] t83121 = true := by
  decide +kernel
def t83120 : CertTree := (.advance 9 11 t120301)
theorem t83120_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,0,5,7,4] [] [] t83120 = true := by
  dsimp only [t83120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120301_ok]
  decide +kernel
def t83119 : CertTree := (.conflictDup 1 3 8 10)
theorem t83119_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,0,5,7,4] [] [] t83119 = true := by
  decide +kernel
def t83118 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83118_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,0,5,7,4] [10] [] t83118 = true := by
  decide +kernel
def t83117 : CertTree := (.advance 9 11 t120300)
theorem t83117_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,9,10,5,7,4] [] [] t83117 = true := by
  dsimp only [t83117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120300_ok]
  decide +kernel
def t83116 : CertTree := (.conflictDup 4 6 8 11)
theorem t83116_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,9,0,5,7,4] [] [] t83116 = true := by
  decide +kernel
def t83115 : CertTree := (.conflictDup 1 3 8 10)
theorem t83115_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,9,0,5,7,4] [] [] t83115 = true := by
  decide +kernel
def t83114 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83114_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,9,0,5,7,4] [10] [] t83114 = true := by
  decide +kernel
def t83113 : CertTree := (.conflictDup 4 6 7 9)
theorem t83113_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,10,5,7,4] [] [] t83113 = true := by
  decide +kernel
def t83112 : CertTree := (.advance 9 11 t120299)
theorem t83112_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,0,5,7,4] [] [] t83112 = true := by
  dsimp only [t83112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120299_ok]
  decide +kernel
def t83111 : CertTree := (.conflictDup 1 3 8 10)
theorem t83111_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,0,5,7,4] [] [] t83111 = true := by
  decide +kernel
def t83110 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83110_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,0,5,7,4] [10] [] t83110 = true := by
  decide +kernel
def t83109 : CertTree := (.conflictDup 4 6 9 11)
theorem t83109_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,7,5,10,4] [] [] t83109 = true := by
  decide +kernel
def t83108 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t83108_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,7,5,0,4] [] [] t83108 = true := by
  decide +kernel
def t83107 : CertTree := (.conflictDup 1 3 7 9)
theorem t83107_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,7,5,0,4] [] [] t83107 = true := by
  decide +kernel
def t83106 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83106_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,7,5,0,4] [10] [] t83106 = true := by
  decide +kernel
def t83105 : CertTree := (.conflictDup 3 5 9 11)
theorem t83105_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,7,5,10,4] [] [] t83105 = true := by
  decide +kernel
def t83104 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t83104_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,7,5,0,4] [] [] t83104 = true := by
  decide +kernel
def t83103 : CertTree := (.conflictDup 1 3 7 9)
theorem t83103_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,7,5,0,4] [] [] t83103 = true := by
  decide +kernel
def t83102 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83102_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,7,5,0,4] [10] [] t83102 = true := by
  decide +kernel
def t83101 : CertTree := (.conflictDup 6 8 8 11)
theorem t83101_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,7,10,5,8,4] [] [] t83101 = true := by
  decide +kernel
def t83100 : CertTree := (.conflictDup 3 5 5 7)
theorem t83100_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,7,0,5,8,4] [] [] t83100 = true := by
  decide +kernel
def t83099 : CertTree := (.conflictDup 1 3 9 11)
theorem t83099_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,7,0,5,8,4] [] [] t83099 = true := by
  decide +kernel
def t83098 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83098_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,7,0,5,8,4] [10] [] t83098 = true := by
  decide +kernel
def t83097 : CertTree := (.conflictDup 6 8 8 11)
theorem t83097_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,7,10,5,8,4] [] [] t83097 = true := by
  decide +kernel
def t83096 : CertTree := (.conflictDup 5 7 8 11)
theorem t83096_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,7,0,5,8,4] [] [] t83096 = true := by
  decide +kernel
def t83095 : CertTree := (.conflictDup 1 3 9 11)
theorem t83095_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,7,0,5,8,4] [] [] t83095 = true := by
  decide +kernel
def t83094 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83094_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,7,0,5,8,4] [10] [] t83094 = true := by
  decide +kernel
def t83093 : CertTree := (.conflictDup 4 6 9 11)
theorem t83093_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,7,0,5,10,4] [] [] t83093 = true := by
  decide +kernel
def t83092 : CertTree := (.conflictDup 5 7 7 9)
theorem t83092_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,7,10,5,0,4] [] [] t83092 = true := by
  decide +kernel
def t83091 : CertTree := (.conflictDup 1 4 4 7)
theorem t83091_ok : checkTreeNode 12 85 11 [1,2,9,10,6,8,7,0,5,0,4] [] [] t83091 = true := by
  decide +kernel
def t83090 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t83090_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,7,0,5,0,4] [10] [] t83090 = true := by
  decide +kernel
def t83089 : CertTree := (.conflictDup 3 5 9 11)
theorem t83089_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,7,0,5,10,4] [] [] t83089 = true := by
  decide +kernel
def t83088 : CertTree := (.conflictDup 4 6 7 9)
theorem t83088_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,7,10,5,0,4] [] [] t83088 = true := by
  decide +kernel
def t83087 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t83087_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,7,0,5,0,4] [] [] t83087 = true := by
  decide +kernel
def t83086 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83086_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,7,0,5,0,4] [10] [] t83086 = true := by
  decide +kernel
def t83085 : CertTree := (.advance 0 3 t120298)
theorem t83085_ok : checkTreeNode 12 85 11 [1,2,8,0,6,9,7,0,5,0,4] [] [] t83085 = true := by
  dsimp only [t83085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120298_ok]
  decide +kernel
def t83084 : CertTree := (.conflictDup 5 7 8 10)
theorem t83084_ok : checkTreeNode 12 85 11 [1,2,9,0,6,7,8,0,5,10,4] [] [] t83084 = true := by
  decide +kernel
def t83083 : CertTree := (.conflictDup 5 7 7 9)
theorem t83083_ok : checkTreeNode 12 85 11 [1,2,9,0,6,7,8,10,5,0,4] [] [] t83083 = true := by
  decide +kernel
def t83082 : CertTree := (.conflictDup 1 4 4 7)
theorem t83082_ok : checkTreeNode 12 85 11 [1,2,9,10,6,7,8,0,5,0,4] [] [] t83082 = true := by
  decide +kernel
def t83081 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t83081_ok : checkTreeNode 12 85 11 [1,2,9,0,6,7,8,0,5,0,4] [10] [] t83081 = true := by
  decide +kernel
def t83080 : CertTree := (.conflictDup 3 5 9 11)
theorem t83080_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,9,0,5,10,4] [] [] t83080 = true := by
  decide +kernel
def t83079 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t83079_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,9,10,5,0,4] [] [] t83079 = true := by
  decide +kernel
def t83078 : CertTree := (.conflictDup 0 3 4 6)
theorem t83078_ok : checkTreeNode 12 85 11 [1,2,10,8,6,7,9,0,5,0,4] [] [] t83078 = true := by
  decide +kernel
def t83077 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83077_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,9,0,5,0,4] [10] [] t83077 = true := by
  decide +kernel
def t83076 : CertTree := (.advance 0 3 t120297)
theorem t83076_ok : checkTreeNode 12 85 11 [1,2,8,0,6,7,9,0,5,0,4] [] [] t83076 = true := by
  dsimp only [t83076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120297_ok]
  decide +kernel
def t83075 : CertTree := (.conflictDup 4 6 8 10)
theorem t83075_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,8,0,5,10,4] [] [] t83075 = true := by
  decide +kernel
def t83074 : CertTree := (.conflictDup 4 6 7 9)
theorem t83074_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,8,10,5,0,4] [] [] t83074 = true := by
  decide +kernel
def t83073 : CertTree := (.conflictDup 2 4 5 7)
theorem t83073_ok : checkTreeNode 12 85 11 [1,2,10,7,6,9,8,0,5,0,4] [] [] t83073 = true := by
  decide +kernel
def t83072 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83072_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,8,0,5,0,4] [10] [] t83072 = true := by
  decide +kernel
def t83071 : CertTree := (.conflictDup 4 6 9 11)
theorem t83071_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,9,0,5,10,4] [] [] t83071 = true := by
  decide +kernel
def t83070 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t83070_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,9,10,5,0,4] [] [] t83070 = true := by
  decide +kernel
def t83069 : CertTree := (.conflictDup 2 4 5 7)
theorem t83069_ok : checkTreeNode 12 85 11 [1,2,10,7,6,8,9,0,5,0,4] [] [] t83069 = true := by
  decide +kernel
def t83068 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83068_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,9,0,5,0,4] [10] [] t83068 = true := by
  decide +kernel
def t83067 : CertTree := (.branch false t120292 [(3,t120293),(5,t120294),(7,t120295),(9,t120296)])
theorem t83067_ok : checkTreeNode 12 85 11 [1,2,7,0,6,0,8,0,5,0,4] [] [] t83067 = true := by
  dsimp only [t83067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120292_ok,t120293_ok,t120294_ok,t120295_ok,t120296_ok]
  decide +kernel
def t83066 : CertTree := (.branch false t120287 [(3,t120288),(6,t120289),(7,t120290),(9,t120291)])
theorem t83066_ok : checkTreeNode 12 85 11 [1,2,7,0,6,8,0,0,5,0,4] [] [] t83066 = true := by
  dsimp only [t83066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120287_ok,t120288_ok,t120289_ok,t120290_ok,t120291_ok]
  decide +kernel
def t47448 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47448_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,9,8,5,7,4] [] [] t47448 = true := by
  decide +kernel
def t47447 : CertTree := (.dual 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t47447_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,0,8,5,7,4] [] [] t47447 = true := by
  decide +kernel
def t47446 : CertTree := (.branch false t83134 [(2,t83135),(5,t83136),(6,t83137)])
theorem t47446_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,0,8,5,7,4] [] [] t47446 = true := by
  dsimp only [t47446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83134_ok,t83135_ok,t83136_ok,t83137_ok]
  decide +kernel
def t47445 : CertTree := (.conflictDup 1 3 9 11)
theorem t47445_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,0,8,5,7,4] [] [] t47445 = true := by
  decide +kernel
def t47444 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t47444_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,0,8,5,7,4] [9] [] t47444 = true := by
  decide +kernel
def t47443 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47443_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,9,5,7,4] [] [] t47443 = true := by
  decide +kernel
def t47442 : CertTree := (.branch false t83130 [(2,t83131),(3,t83132),(7,t83133)])
theorem t47442_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,8,0,5,7,4] [] [] t47442 = true := by
  dsimp only [t47442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83130_ok,t83131_ok,t83132_ok,t83133_ok]
  decide +kernel
def t47441 : CertTree := (.branch false t83126 [(2,t83127),(5,t83128),(7,t83129)])
theorem t47441_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,8,0,5,7,4] [] [] t47441 = true := by
  dsimp only [t47441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83126_ok,t83127_ok,t83128_ok,t83129_ok]
  decide +kernel
def t47440 : CertTree := (.conflictDup 1 3 9 11)
theorem t47440_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,8,0,5,7,4] [] [] t47440 = true := by
  decide +kernel
def t47439 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t47439_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,0,5,7,4] [9] [] t47439 = true := by
  decide +kernel
def t47438 : CertTree := (.conflictDup 4 6 7 9)
theorem t47438_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,9,5,7,4] [] [] t47438 = true := by
  decide +kernel
def t47437 : CertTree := (.branch false t83122 [(2,t83123),(3,t83124),(7,t83125)])
theorem t47437_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,0,5,7,4] [] [] t47437 = true := by
  dsimp only [t47437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83122_ok,t83123_ok,t83124_ok,t83125_ok]
  decide +kernel
def t47436 : CertTree := (.branch false t83118 [(2,t83119),(6,t83120),(7,t83121)])
theorem t47436_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,0,5,7,4] [] [] t47436 = true := by
  dsimp only [t47436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83118_ok,t83119_ok,t83120_ok,t83121_ok]
  decide +kernel
def t47435 : CertTree := (.conflictDup 1 3 9 11)
theorem t47435_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,0,5,7,4] [] [] t47435 = true := by
  decide +kernel
def t47434 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t47434_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,0,5,7,4] [9] [] t47434 = true := by
  decide +kernel
def t47433 : CertTree := (.conflictDup 3 5 7 9)
theorem t47433_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,9,5,7,4] [] [] t47433 = true := by
  decide +kernel
def t47432 : CertTree := (.branch false t83114 [(2,t83115),(5,t83116),(7,t83117)])
theorem t47432_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,0,5,7,4] [] [] t47432 = true := by
  dsimp only [t47432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83114_ok,t83115_ok,t83116_ok,t83117_ok]
  decide +kernel
def t47431 : CertTree := (.branch false t83110 [(2,t83111),(6,t83112),(7,t83113)])
theorem t47431_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,0,5,7,4] [] [] t47431 = true := by
  dsimp only [t47431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83110_ok,t83111_ok,t83112_ok,t83113_ok]
  decide +kernel
def t47430 : CertTree := (.conflictDup 1 3 9 11)
theorem t47430_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,0,5,7,4] [] [] t47430 = true := by
  decide +kernel
def t47429 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t47429_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,0,5,7,4] [9] [] t47429 = true := by
  decide +kernel
def t47428 : CertTree := (.conflictDup 4 6 8 10)
theorem t47428_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,7,5,9,4] [] [] t47428 = true := by
  decide +kernel
def t47427 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t47427_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,7,5,0,4] [] [] t47427 = true := by
  decide +kernel
def t47426 : CertTree := (.branch false t83106 [(2,t83107),(6,t83108),(9,t83109)])
theorem t47426_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,7,5,0,4] [] [] t47426 = true := by
  dsimp only [t47426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83106_ok,t83107_ok,t83108_ok,t83109_ok]
  decide +kernel
def t47425 : CertTree := (.conflictDup 0 3 7 9)
theorem t47425_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,7,5,0,4] [] [] t47425 = true := by
  decide +kernel
def t47424 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47424_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,7,5,0,4] [9] [] t47424 = true := by
  decide +kernel
def t47423 : CertTree := (.conflictDup 3 5 8 10)
theorem t47423_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,7,5,9,4] [] [] t47423 = true := by
  decide +kernel
def t47422 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t47422_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,7,5,0,4] [] [] t47422 = true := by
  decide +kernel
def t47421 : CertTree := (.branch false t83102 [(2,t83103),(6,t83104),(9,t83105)])
theorem t47421_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,7,5,0,4] [] [] t47421 = true := by
  dsimp only [t47421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83102_ok,t83103_ok,t83104_ok,t83105_ok]
  decide +kernel
def t47420 : CertTree := (.conflictDup 0 3 7 9)
theorem t47420_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,7,5,0,4] [] [] t47420 = true := by
  decide +kernel
def t47419 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47419_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,7,5,0,4] [9] [] t47419 = true := by
  decide +kernel
def t47418 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t47418_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,9,5,8,4] [] [] t47418 = true := by
  decide +kernel
def t47417 : CertTree := (.branch false t83098 [(2,t83099),(3,t83100),(7,t83101)])
theorem t47417_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,7,0,5,8,4] [] [] t47417 = true := by
  dsimp only [t47417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83098_ok,t83099_ok,t83100_ok,t83101_ok]
  decide +kernel
def t47416 : CertTree := (.branch false t83094 [(2,t83095),(5,t83096),(7,t83097)])
theorem t47416_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,7,0,5,8,4] [] [] t47416 = true := by
  dsimp only [t47416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83094_ok,t83095_ok,t83096_ok,t83097_ok]
  decide +kernel
def t47415 : CertTree := (.conflictDup 0 3 9 11)
theorem t47415_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,7,0,5,8,4] [] [] t47415 = true := by
  decide +kernel
def t47414 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t47414_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,0,5,8,4] [9] [] t47414 = true := by
  decide +kernel
def t47413 : CertTree := (.conflictDup 4 6 8 10)
theorem t47413_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,0,5,9,4] [] [] t47413 = true := by
  decide +kernel
def t47412 : CertTree := (.conflictDup 4 6 7 9)
theorem t47412_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,9,5,0,4] [] [] t47412 = true := by
  decide +kernel
def t47411 : CertTree := (.conflictDup 3 5 5 7)
theorem t47411_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,7,0,5,0,4] [] [] t47411 = true := by
  decide +kernel
def t47410 : CertTree := (.branch false t83090 [(3,t83091),(7,t83092),(9,t83093)])
theorem t47410_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,7,0,5,0,4] [] [] t47410 = true := by
  dsimp only [t47410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83090_ok,t83091_ok,t83092_ok,t83093_ok]
  decide +kernel
def t47409 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t47409_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,0,5,0,4] [9] [] t47409 = true := by
  decide +kernel
def t47408 : CertTree := (.conflictDup 3 5 8 10)
theorem t47408_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,0,5,9,4] [] [] t47408 = true := by
  decide +kernel
def t47407 : CertTree := (.conflictDup 3 5 7 9)
theorem t47407_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,9,5,0,4] [] [] t47407 = true := by
  decide +kernel
def t47406 : CertTree := (.branch false t83086 [(2,t83087),(7,t83088),(9,t83089)])
theorem t47406_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,7,0,5,0,4] [] [] t47406 = true := by
  dsimp only [t47406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83086_ok,t83087_ok,t83088_ok,t83089_ok]
  decide +kernel
def t47405 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47405_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,7,0,5,0,4] [] [] t47405 = true := by
  decide +kernel
def t47404 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t47404_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,0,5,0,4] [9] [] t47404 = true := by
  decide +kernel
def t47403 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t47403_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,7,0,5,9,4] [] [] t47403 = true := by
  decide +kernel
def t47402 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t47402_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,7,9,5,0,4] [] [] t47402 = true := by
  decide +kernel
def t47401 : CertTree := (.advance 1 3 t83085)
theorem t47401_ok : checkTreeNode 12 85 10 [1,2,8,0,6,9,7,0,5,0,4] [] [] t47401 = true := by
  dsimp only [t47401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83085_ok]
  decide +kernel
def t47400 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47400_ok : checkTreeNode 12 85 10 [1,2,8,9,6,0,7,0,5,0,4] [] [] t47400 = true := by
  decide +kernel
def t47399 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t47399_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,7,0,5,0,4] [9] [] t47399 = true := by
  decide +kernel
def t47398 : CertTree := (.conflictDup 4 6 9 11)
theorem t47398_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,0,5,9,4] [] [] t47398 = true := by
  decide +kernel
def t47397 : CertTree := (.dual 25 [(1,p 0x5cb5245a902d4714a30f34518828c2),(1,p 0x2e5a922d4816a38f2c518828c2),(2,p 0xb96a48b1c318818c2)] [])
theorem t47397_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,9,5,0,4] [] [] t47397 = true := by
  decide +kernel
def t47396 : CertTree := (.conflictDup 3 5 5 7)
theorem t47396_ok : checkTreeNode 12 85 10 [1,2,0,9,6,7,8,0,5,0,4] [] [] t47396 = true := by
  decide +kernel
def t47395 : CertTree := (.branch false t83081 [(3,t83082),(7,t83083),(9,t83084)])
theorem t47395_ok : checkTreeNode 12 85 10 [1,2,9,0,6,7,8,0,5,0,4] [] [] t47395 = true := by
  dsimp only [t47395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83081_ok,t83082_ok,t83083_ok,t83084_ok]
  decide +kernel
def t47394 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t47394_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,0,5,0,4] [9] [] t47394 = true := by
  decide +kernel
def t47393 : CertTree := (.conflictDup 4 6 9 11)
theorem t47393_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,0,5,9,4] [] [] t47393 = true := by
  decide +kernel
def t47392 : CertTree := (.conflictDup 3 5 7 9)
theorem t47392_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,9,5,0,4] [] [] t47392 = true := by
  decide +kernel
def t47391 : CertTree := (.branch false t83077 [(2,t83078),(7,t83079),(9,t83080)])
theorem t47391_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,9,0,5,0,4] [] [] t47391 = true := by
  dsimp only [t47391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83077_ok,t83078_ok,t83079_ok,t83080_ok]
  decide +kernel
def t47390 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t47390_ok : checkTreeNode 12 85 10 [1,2,9,8,6,7,0,0,5,0,4] [] [] t47390 = true := by
  decide +kernel
def t47389 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t47389_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,0,5,0,4] [9] [] t47389 = true := by
  decide +kernel
def t47388 : CertTree := (.conflictDup 4 6 9 11)
theorem t47388_ok : checkTreeNode 12 85 10 [1,2,8,0,6,7,0,0,5,9,4] [] [] t47388 = true := by
  decide +kernel
def t47387 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730839468a41852082902),(417,p 0x5a944473982108),(2083,p 0x16a50739c2108)] [])
theorem t47387_ok : checkTreeNode 12 85 10 [1,2,8,0,6,7,0,9,5,0,4] [] [] t47387 = true := by
  decide +kernel
def t47386 : CertTree := (.advance 1 3 t83076)
theorem t47386_ok : checkTreeNode 12 85 10 [1,2,8,0,6,7,9,0,5,0,4] [] [] t47386 = true := by
  dsimp only [t47386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83076_ok]
  decide +kernel
def t47385 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t47385_ok : checkTreeNode 12 85 10 [1,2,8,9,6,7,0,0,5,0,4] [] [] t47385 = true := by
  decide +kernel
def t47384 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t47384_ok : checkTreeNode 12 85 10 [1,2,8,0,6,7,0,0,5,0,4] [9] [] t47384 = true := by
  decide +kernel
def t47383 : CertTree := (.conflictDup 3 5 9 11)
theorem t47383_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,0,5,9,4] [] [] t47383 = true := by
  decide +kernel
def t47382 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t47382_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,9,5,0,4] [] [] t47382 = true := by
  decide +kernel
def t47381 : CertTree := (.branch false t83072 [(2,t83073),(7,t83074),(9,t83075)])
theorem t47381_ok : checkTreeNode 12 85 10 [1,2,0,7,6,9,8,0,5,0,4] [] [] t47381 = true := by
  dsimp only [t47381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83072_ok,t83073_ok,t83074_ok,t83075_ok]
  decide +kernel
def t47380 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47380_ok : checkTreeNode 12 85 10 [1,2,9,7,6,0,8,0,5,0,4] [] [] t47380 = true := by
  decide +kernel
def t47379 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t47379_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,0,5,0,4] [9] [] t47379 = true := by
  decide +kernel
def t47378 : CertTree := (.conflictDup 3 5 9 11)
theorem t47378_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,0,5,9,4] [] [] t47378 = true := by
  decide +kernel
def t47377 : CertTree := (.conflictDup 4 6 7 9)
theorem t47377_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,9,5,0,4] [] [] t47377 = true := by
  decide +kernel
def t47376 : CertTree := (.branch false t83068 [(2,t83069),(7,t83070),(9,t83071)])
theorem t47376_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,9,0,5,0,4] [] [] t47376 = true := by
  dsimp only [t47376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83068_ok,t83069_ok,t83070_ok,t83071_ok]
  decide +kernel
def t47375 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t47375_ok : checkTreeNode 12 85 10 [1,2,9,7,6,8,0,0,5,0,4] [] [] t47375 = true := by
  decide +kernel
def t47374 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t47374_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,0,5,0,4] [9] [] t47374 = true := by
  decide +kernel
def t47373 : CertTree := (.advance 0 3 t83067)
theorem t47373_ok : checkTreeNode 12 85 10 [1,2,7,0,6,0,8,0,5,0,4] [] [] t47373 = true := by
  dsimp only [t47373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83067_ok]
  decide +kernel
def t47372 : CertTree := (.advance 0 3 t83066)
theorem t47372_ok : checkTreeNode 12 85 10 [1,2,7,0,6,8,0,0,5,0,4] [] [] t47372 = true := by
  dsimp only [t47372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83066_ok]
  decide +kernel
def t24074 : CertTree := (.branch false t47444 [(2,t47445),(3,t47446),(5,t47447),(6,t47448)])
theorem t24074_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,8,5,7,4] [] [] t24074 = true := by
  dsimp only [t24074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47444_ok,t47445_ok,t47446_ok,t47447_ok,t47448_ok]
  decide +kernel
def t24073 : CertTree := (.branch false t47439 [(2,t47440),(3,t47441),(5,t47442),(7,t47443)])
theorem t24073_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,0,5,7,4] [] [] t24073 = true := by
  dsimp only [t24073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47439_ok,t47440_ok,t47441_ok,t47442_ok,t47443_ok]
  decide +kernel
def t24072 : CertTree := (.branch false t47434 [(2,t47435),(3,t47436),(6,t47437),(7,t47438)])
theorem t24072_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,0,5,7,4] [] [] t24072 = true := by
  dsimp only [t24072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47434_ok,t47435_ok,t47436_ok,t47437_ok,t47438_ok]
  decide +kernel
def t24071 : CertTree := (.branch false t47429 [(2,t47430),(5,t47431),(6,t47432),(7,t47433)])
theorem t24071_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,0,5,7,4] [] [] t24071 = true := by
  dsimp only [t24071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47429_ok,t47430_ok,t47431_ok,t47432_ok,t47433_ok]
  decide +kernel
def t24070 : CertTree := (.conflictDup 0 3 9 11)
theorem t24070_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,0,5,7,4] [] [] t24070 = true := by
  decide +kernel
def t24069 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t24069_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,0,5,7,4] [8] [] t24069 = true := by
  decide +kernel
def t24068 : CertTree := (.conflictDup 7 9 9 11)
theorem t24068_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,5,8,4] [] [] t24068 = true := by
  decide +kernel
def t24067 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t24067_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,7,5,0,4] [] [] t24067 = true := by
  decide +kernel
def t24066 : CertTree := (.branch false t47424 [(2,t47425),(3,t47426),(6,t47427),(9,t47428)])
theorem t24066_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,7,5,0,4] [] [] t24066 = true := by
  dsimp only [t24066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47424_ok,t47425_ok,t47426_ok,t47427_ok,t47428_ok]
  decide +kernel
def t24065 : CertTree := (.branch false t47419 [(2,t47420),(5,t47421),(6,t47422),(9,t47423)])
theorem t24065_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,7,5,0,4] [] [] t24065 = true := by
  dsimp only [t24065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47419_ok,t47420_ok,t47421_ok,t47422_ok,t47423_ok]
  decide +kernel
def t24064 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t24064_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,7,5,0,4] [] [] t24064 = true := by
  decide +kernel
def t24063 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t24063_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,5,0,4] [8] [] t24063 = true := by
  decide +kernel
def t24062 : CertTree := (.branch false t47414 [(2,t47415),(3,t47416),(5,t47417),(7,t47418)])
theorem t24062_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,5,8,4] [] [] t24062 = true := by
  dsimp only [t24062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47414_ok,t47415_ok,t47416_ok,t47417_ok,t47418_ok]
  decide +kernel
def t24061 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t24061_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,8,5,0,4] [] [] t24061 = true := by
  decide +kernel
def t24060 : CertTree := (.branch false t47409 [(2,t47410),(3,t47411),(7,t47412),(9,t47413)])
theorem t24060_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,7,0,5,0,4] [] [] t24060 = true := by
  dsimp only [t24060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47409_ok,t47410_ok,t47411_ok,t47412_ok,t47413_ok]
  decide +kernel
def t24059 : CertTree := (.branch false t47404 [(2,t47405),(5,t47406),(7,t47407),(9,t47408)])
theorem t24059_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,7,0,5,0,4] [] [] t24059 = true := by
  dsimp only [t24059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47404_ok,t47405_ok,t47406_ok,t47407_ok,t47408_ok]
  decide +kernel
def t24058 : CertTree := (.branch false t47399 [(3,t47400),(5,t47401),(7,t47402),(9,t47403)])
theorem t24058_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,7,0,5,0,4] [] [] t24058 = true := by
  dsimp only [t24058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47399_ok,t47400_ok,t47401_ok,t47402_ok,t47403_ok]
  decide +kernel
def t24057 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t24057_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,5,0,4] [8] [] t24057 = true := by
  decide +kernel
def t24056 : CertTree := (.conflictDup 4 6 8 10)
theorem t24056_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,5,8,4] [] [] t24056 = true := by
  decide +kernel
def t24055 : CertTree := (.conflictDup 4 6 7 9)
theorem t24055_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,8,5,0,4] [] [] t24055 = true := by
  decide +kernel
def t24054 : CertTree := (.branch false t47394 [(2,t47395),(3,t47396),(7,t47397),(9,t47398)])
theorem t24054_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,8,0,5,0,4] [] [] t24054 = true := by
  dsimp only [t24054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47394_ok,t47395_ok,t47396_ok,t47397_ok,t47398_ok]
  decide +kernel
def t24053 : CertTree := (.branch false t47389 [(2,t47390),(6,t47391),(7,t47392),(9,t47393)])
theorem t24053_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,0,0,5,0,4] [] [] t24053 = true := by
  dsimp only [t24053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47389_ok,t47390_ok,t47391_ok,t47392_ok,t47393_ok]
  decide +kernel
def t24052 : CertTree := (.branch false t47384 [(3,t47385),(6,t47386),(7,t47387),(9,t47388)])
theorem t24052_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,0,0,5,0,4] [] [] t24052 = true := by
  dsimp only [t24052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47384_ok,t47385_ok,t47386_ok,t47387_ok,t47388_ok]
  decide +kernel
def t24051 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t24051_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,5,0,4] [8] [] t24051 = true := by
  decide +kernel
def t24050 : CertTree := (.conflictDup 3 5 8 10)
theorem t24050_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,5,8,4] [] [] t24050 = true := by
  decide +kernel
def t24049 : CertTree := (.conflictDup 3 5 7 9)
theorem t24049_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,8,5,0,4] [] [] t24049 = true := by
  decide +kernel
def t24048 : CertTree := (.branch false t47379 [(2,t47380),(5,t47381),(7,t47382),(9,t47383)])
theorem t24048_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,8,0,5,0,4] [] [] t24048 = true := by
  dsimp only [t24048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47379_ok,t47380_ok,t47381_ok,t47382_ok,t47383_ok]
  decide +kernel
def t24047 : CertTree := (.branch false t47374 [(2,t47375),(6,t47376),(7,t47377),(9,t47378)])
theorem t24047_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,0,0,5,0,4] [] [] t24047 = true := by
  dsimp only [t24047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47374_ok,t47375_ok,t47376_ok,t47377_ok,t47378_ok]
  decide +kernel
def t24046 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t24046_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,0,0,5,0,4] [] [] t24046 = true := by
  decide +kernel
def t24045 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t24045_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,5,0,4] [8] [] t24045 = true := by
  decide +kernel
def t24044 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t24044_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,0,0,5,8,4] [] [] t24044 = true := by
  decide +kernel
def t24043 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t24043_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,0,8,5,0,4] [] [] t24043 = true := by
  decide +kernel
def t24042 : CertTree := (.advance 1 3 t47373)
theorem t24042_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,8,0,5,0,4] [] [] t24042 = true := by
  dsimp only [t24042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47373_ok]
  decide +kernel
def t24041 : CertTree := (.advance 1 3 t47372)
theorem t24041_ok : checkTreeNode 12 85 9 [1,2,7,0,6,8,0,0,5,0,4] [] [] t24041 = true := by
  dsimp only [t24041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47372_ok]
  decide +kernel
def t24040 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t24040_ok : checkTreeNode 12 85 9 [1,2,7,8,6,0,0,0,5,0,4] [] [] t24040 = true := by
  decide +kernel
def t24039 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t24039_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,0,0,5,0,4] [8] [] t24039 = true := by
  decide +kernel
def t11434 : CertTree := (.branch false t24069 [(2,t24070),(3,t24071),(5,t24072),(6,t24073),(7,t24074)])
theorem t11434_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,5,7,4] [] [] t11434 = true := by
  dsimp only [t11434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24069_ok,t24070_ok,t24071_ok,t24072_ok,t24073_ok,t24074_ok]
  decide +kernel
def t11433 : CertTree := (.branch false t24063 [(2,t24064),(3,t24065),(5,t24066),(6,t24067),(9,t24068)])
theorem t11433_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,7,5,0,4] [] [] t11433 = true := by
  dsimp only [t11433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24063_ok,t24064_ok,t24065_ok,t24066_ok,t24067_ok,t24068_ok]
  decide +kernel
def t11432 : CertTree := (.branch false t24057 [(2,t24058),(3,t24059),(5,t24060),(7,t24061),(9,t24062)])
theorem t11432_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,0,5,0,4] [] [] t11432 = true := by
  dsimp only [t11432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24057_ok,t24058_ok,t24059_ok,t24060_ok,t24061_ok,t24062_ok]
  decide +kernel
def t11431 : CertTree := (.branch false t24051 [(2,t24052),(3,t24053),(6,t24054),(7,t24055),(9,t24056)])
theorem t11431_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,0,5,0,4] [] [] t11431 = true := by
  dsimp only [t11431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24051_ok,t24052_ok,t24053_ok,t24054_ok,t24055_ok,t24056_ok]
  decide +kernel
def t11430 : CertTree := (.branch false t24045 [(2,t24046),(5,t24047),(6,t24048),(7,t24049),(9,t24050)])
theorem t11430_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,0,5,0,4] [] [] t11430 = true := by
  dsimp only [t11430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24045_ok,t24046_ok,t24047_ok,t24048_ok,t24049_ok,t24050_ok]
  decide +kernel
def t11429 : CertTree := (.branch false t24039 [(3,t24040),(5,t24041),(6,t24042),(7,t24043),(9,t24044)])
theorem t11429_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,0,5,0,4] [] [] t11429 = true := by
  dsimp only [t11429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24039_ok,t24040_ok,t24041_ok,t24042_ok,t24043_ok,t24044_ok]
  decide +kernel
def t11428 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t11428_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,5,0,4] [7] [] t11428 = true := by
  decide +kernel
def t4591 : CertTree := (.branch false t11428 [(2,t11429),(3,t11430),(5,t11431),(6,t11432),(7,t11433),(9,t11434)])
theorem t4591_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,0,5,0,4] [] [] t4591 = true := by
  dsimp only [t4591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11428_ok,t11429_ok,t11430_ok,t11431_ok,t11432_ok,t11433_ok,t11434_ok]
  decide +kernel
end Pure12L85
