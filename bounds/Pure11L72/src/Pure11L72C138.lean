import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210594 : CertTree := (.conflictDup 3 5 6 8)
theorem t210594_ok : checkTreeNode 11 72 14 [1,0,7,3,12,8,13,2,4,5] [] [] t210594 = true := by
  decide +kernel
def t210593 : CertTree := (.conflictDup 1 3 4 6)
theorem t210593_ok : checkTreeNode 11 72 14 [1,13,7,3,12,8,0,2,4,5] [] [] t210593 = true := by
  decide +kernel
def t210592 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210592_ok : checkTreeNode 11 72 14 [1,0,7,3,12,8,0,2,4,5] [13] [] t210592 = true := by
  decide +kernel
def t189168 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t189168_ok : checkTreeNode 11 72 13 [1,0,7,3,0,8,12,2,4,5] [] [] t189168 = true := by
  decide +kernel
def t189167 : CertTree := (.branch false t210592 [(1,t210593),(6,t210594)])
theorem t189167_ok : checkTreeNode 11 72 13 [1,0,7,3,12,8,0,2,4,5] [] [] t189167 = true := by
  dsimp only [t189167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210592_ok,t210593_ok,t210594_ok]
  decide +kernel
def t189166 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t189166_ok : checkTreeNode 11 72 13 [1,12,7,3,0,8,0,2,4,5] [] [] t189166 = true := by
  decide +kernel
def t189165 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t189165_ok : checkTreeNode 11 72 13 [1,0,7,3,0,8,0,2,4,5] [12] [] t189165 = true := by
  decide +kernel
def t189164 : CertTree := (.conflictDup 5 7 7 10)
theorem t189164_ok : checkTreeNode 11 72 13 [1,7,0,3,10,12,4,2,9,5] [] [] t189164 = true := by
  decide +kernel
def t189163 : CertTree := (.conflictDup 0 3 6 10)
theorem t189163_ok : checkTreeNode 11 72 13 [1,7,12,3,10,0,4,2,9,5] [] [] t189163 = true := by
  decide +kernel
def t189162 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189162_ok : checkTreeNode 11 72 13 [1,7,0,3,10,0,4,2,9,5] [12] [] t189162 = true := by
  decide +kernel
def t158961 : CertTree := (.branch false t189165 [(1,t189166),(4,t189167),(6,t189168)])
theorem t158961_ok : checkTreeNode 11 72 12 [1,0,7,3,0,8,0,2,4,5] [] [] t158961 = true := by
  dsimp only [t158961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189165_ok,t189166_ok,t189167_ok,t189168_ok]
  decide +kernel
def t158960 : CertTree := (.branch false t189162 [(2,t189163),(5,t189164)])
theorem t158960_ok : checkTreeNode 11 72 12 [1,7,0,3,10,0,4,2,9,5] [] [] t158960 = true := by
  dsimp only [t158960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189162_ok,t189163_ok,t189164_ok]
  decide +kernel
def t158959 : CertTree := (.conflictDup 5 7 8 10)
theorem t158959_ok : checkTreeNode 11 72 12 [1,5,0,3,9,4,11,2,8,7] [] [] t158959 = true := by
  decide +kernel
def t158958 : CertTree := (.conflictDup 0 3 7 10)
theorem t158958_ok : checkTreeNode 11 72 12 [1,5,11,3,9,4,0,2,8,7] [] [] t158958 = true := by
  decide +kernel
def t158957 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158957_ok : checkTreeNode 11 72 12 [1,5,0,3,9,4,0,2,8,7] [11] [] t158957 = true := by
  decide +kernel
def t122261 : CertTree := (.advance 7 10 t158961)
theorem t122261_ok : checkTreeNode 11 72 11 [1,0,7,3,0,8,0,2,4,5] [] [] t122261 = true := by
  dsimp only [t122261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158961_ok]
  decide +kernel
def t122260 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t122260_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,10,2,4,7] [] [] t122260 = true := by
  decide +kernel
def t122259 : CertTree := (.conflictDup 3 5 7 10)
theorem t122259_ok : checkTreeNode 11 72 11 [1,8,0,3,10,5,0,2,4,7] [] [] t122259 = true := by
  decide +kernel
def t122258 : CertTree := (.conflictDup 2 4 7 10)
theorem t122258_ok : checkTreeNode 11 72 11 [1,8,10,3,0,5,0,2,4,7] [] [] t122258 = true := by
  decide +kernel
def t122257 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122257_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,0,2,4,7] [10] [] t122257 = true := by
  decide +kernel
def t122256 : CertTree := (.conflictDup 5 7 7 10)
theorem t122256_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,10,2,4,9] [] [] t122256 = true := by
  decide +kernel
def t122255 : CertTree := (.conflictDup 3 5 8 10)
theorem t122255_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,0,2,4,9] [] [] t122255 = true := by
  decide +kernel
def t122254 : CertTree := (.conflictDup 2 4 8 10)
theorem t122254_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,0,2,4,9] [] [] t122254 = true := by
  decide +kernel
def t122253 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122253_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,0,2,4,9] [10] [] t122253 = true := by
  decide +kernel
def t122252 : CertTree := (.conflictDup 5 7 8 10)
theorem t122252_ok : checkTreeNode 11 72 11 [1,7,0,3,0,10,4,2,9,5] [] [] t122252 = true := by
  decide +kernel
def t122251 : CertTree := (.advance 7 9 t158960)
theorem t122251_ok : checkTreeNode 11 72 11 [1,7,0,3,10,0,4,2,9,5] [] [] t122251 = true := by
  dsimp only [t122251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158960_ok]
  decide +kernel
def t122250 : CertTree := (.conflictDup 1 4 6 10)
theorem t122250_ok : checkTreeNode 11 72 11 [1,7,10,3,0,0,4,2,9,5] [] [] t122250 = true := by
  decide +kernel
def t122249 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122249_ok : checkTreeNode 11 72 11 [1,7,0,3,0,0,4,2,9,5] [10] [] t122249 = true := by
  decide +kernel
def t122248 : CertTree := (.conflictDup 3 5 7 9)
theorem t122248_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,4,2,10,5] [] [] t122248 = true := by
  decide +kernel
def t122247 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c24418820c2)] [])
theorem t122247_ok : checkTreeNode 11 72 11 [1,7,0,3,9,10,4,2,0,5] [] [] t122247 = true := by
  decide +kernel
def t122246 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122246_ok : checkTreeNode 11 72 11 [1,7,10,3,9,0,4,2,0,5] [] [] t122246 = true := by
  decide +kernel
def t122245 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122245_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,4,2,0,5] [10] [] t122245 = true := by
  decide +kernel
def t122244 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t122244_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,10,2,5,6] [] [] t122244 = true := by
  decide +kernel
def t122243 : CertTree := (.conflictDup 3 5 7 10)
theorem t122243_ok : checkTreeNode 11 72 11 [1,8,0,3,10,4,0,2,5,6] [] [] t122243 = true := by
  decide +kernel
def t122242 : CertTree := (.conflictDup 2 4 7 10)
theorem t122242_ok : checkTreeNode 11 72 11 [1,8,10,3,0,4,0,2,5,6] [] [] t122242 = true := by
  decide +kernel
def t122241 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122241_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,0,2,5,6] [10] [] t122241 = true := by
  decide +kernel
def t122240 : CertTree := (.branch false t158957 [(2,t158958),(6,t158959)])
theorem t122240_ok : checkTreeNode 11 72 11 [1,5,0,3,9,4,0,2,8,7] [] [] t122240 = true := by
  dsimp only [t122240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158957_ok,t158958_ok,t158959_ok]
  decide +kernel
def t122239 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t122239_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,10,2,7,8] [] [] t122239 = true := by
  decide +kernel
def t122238 : CertTree := (.conflictDup 3 6 7 10)
theorem t122238_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,0,2,7,8] [] [] t122238 = true := by
  decide +kernel
def t122237 : CertTree := (.conflictDup 1 3 8 10)
theorem t122237_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,0,2,7,8] [] [] t122237 = true := by
  decide +kernel
def t122236 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122236_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,2,7,8] [10] [] t122236 = true := by
  decide +kernel
def t83584 : CertTree := (.advance 2 4 t122261)
theorem t83584_ok : checkTreeNode 11 72 10 [1,0,7,3,0,8,0,2,4,5] [] [] t83584 = true := by
  dsimp only [t83584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122261_ok]
  decide +kernel
def t83583 : CertTree := (.branch false t122257 [(2,t122258),(4,t122259),(6,t122260)])
theorem t83583_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,0,2,4,7] [] [] t83583 = true := by
  dsimp only [t83583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122257_ok,t122258_ok,t122259_ok,t122260_ok]
  decide +kernel
def t83582 : CertTree := (.branch false t122253 [(2,t122254),(4,t122255),(6,t122256)])
theorem t83582_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,2,4,9] [] [] t83582 = true := by
  dsimp only [t83582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122253_ok,t122254_ok,t122255_ok,t122256_ok]
  decide +kernel
def t83581 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83581_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,9,2,4,0] [] [] t83581 = true := by
  decide +kernel
def t83580 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83580_ok : checkTreeNode 11 72 10 [1,7,0,3,9,5,0,2,4,0] [] [] t83580 = true := by
  decide +kernel
def t83579 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83579_ok : checkTreeNode 11 72 10 [1,7,9,3,0,5,0,2,4,0] [] [] t83579 = true := by
  decide +kernel
def t83578 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83578_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,2,4,0] [9] [] t83578 = true := by
  decide +kernel
def t83577 : CertTree := (.branch false t122249 [(2,t122250),(4,t122251),(5,t122252)])
theorem t83577_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,4,2,9,5] [] [] t83577 = true := by
  dsimp only [t83577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122249_ok,t122250_ok,t122251_ok,t122252_ok]
  decide +kernel
def t83576 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t83576_ok : checkTreeNode 11 72 10 [1,7,0,3,0,9,4,2,0,5] [] [] t83576 = true := by
  decide +kernel
def t83575 : CertTree := (.branch false t122245 [(2,t122246),(5,t122247),(8,t122248)])
theorem t83575_ok : checkTreeNode 11 72 10 [1,7,0,3,9,0,4,2,0,5] [] [] t83575 = true := by
  dsimp only [t83575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122245_ok,t122246_ok,t122247_ok,t122248_ok]
  decide +kernel
def t83574 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4d11ca40a51852882942),(833,p 0x1529281493913c52902946),(417,p 0xa94940949c89e2948)] [])
theorem t83574_ok : checkTreeNode 11 72 10 [1,7,9,3,0,0,4,2,0,5] [] [] t83574 = true := by
  decide +kernel
def t83573 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83573_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,4,2,0,5] [9] [] t83573 = true := by
  decide +kernel
def t83572 : CertTree := (.conflictDup 6 8 8 10)
theorem t83572_ok : checkTreeNode 11 72 10 [1,0,7,3,0,4,9,2,6,5] [] [] t83572 = true := by
  decide +kernel
def t83571 : CertTree := (.conflictDup 4 6 7 10)
theorem t83571_ok : checkTreeNode 11 72 10 [1,0,7,3,9,4,0,2,6,5] [] [] t83571 = true := by
  decide +kernel
def t83570 : CertTree := (.conflictDup 0 2 2 4)
theorem t83570_ok : checkTreeNode 11 72 10 [1,9,7,3,0,4,0,2,6,5] [] [] t83570 = true := by
  decide +kernel
def t83569 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t83569_ok : checkTreeNode 11 72 10 [1,0,7,3,0,4,0,2,6,5] [9] [] t83569 = true := by
  decide +kernel
def t83568 : CertTree := (.conflictDup 5 7 8 10)
theorem t83568_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,9,2,8,5] [] [] t83568 = true := by
  decide +kernel
def t83567 : CertTree := (.conflictDup 4 6 8 10)
theorem t83567_ok : checkTreeNode 11 72 10 [1,6,0,3,9,4,0,2,8,5] [] [] t83567 = true := by
  decide +kernel
def t83566 : CertTree := (.conflictDup 1 3 7 10)
theorem t83566_ok : checkTreeNode 11 72 10 [1,6,9,3,0,4,0,2,8,5] [] [] t83566 = true := by
  decide +kernel
def t83565 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83565_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,0,2,8,5] [9] [] t83565 = true := by
  decide +kernel
def t83564 : CertTree := (.conflictDup 3 5 7 9)
theorem t83564_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,0,2,9,5] [] [] t83564 = true := by
  decide +kernel
def t83563 : CertTree := (.conflictDup 3 5 6 8)
theorem t83563_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,9,2,0,5] [] [] t83563 = true := by
  decide +kernel
def t83562 : CertTree := (.conflictDup 2 4 4 6)
theorem t83562_ok : checkTreeNode 11 72 10 [1,6,9,3,8,4,0,2,0,5] [] [] t83562 = true := by
  decide +kernel
def t83561 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83561_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,0,2,0,5] [9] [] t83561 = true := by
  decide +kernel
def t83560 : CertTree := (.branch false t122241 [(2,t122242),(4,t122243),(6,t122244)])
theorem t83560_ok : checkTreeNode 11 72 10 [1,8,0,3,0,4,0,2,5,6] [] [] t83560 = true := by
  dsimp only [t83560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122241_ok,t122242_ok,t122243_ok,t122244_ok]
  decide +kernel
def t83559 : CertTree := (.conflictDup 5 8 8 10)
theorem t83559_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,9,2,8,7] [] [] t83559 = true := by
  decide +kernel
def t83558 : CertTree := (.advance 7 9 t122240)
theorem t83558_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,0,2,8,7] [] [] t83558 = true := by
  dsimp only [t83558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122240_ok]
  decide +kernel
def t83557 : CertTree := (.conflictDup 0 3 8 10)
theorem t83557_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,0,2,8,7] [] [] t83557 = true := by
  decide +kernel
def t83556 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83556_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,2,8,7] [9] [] t83556 = true := by
  decide +kernel
def t83555 : CertTree := (.branch false t122236 [(2,t122237),(4,t122238),(6,t122239)])
theorem t83555_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,2,7,8] [] [] t83555 = true := by
  dsimp only [t83555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122236_ok,t122237_ok,t122238_ok,t122239_ok]
  decide +kernel
def t49498 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t49498_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,8,2,4,5] [] [] t49498 = true := by
  decide +kernel
def t49497 : CertTree := (.conflictDup 3 5 7 10)
theorem t49497_ok : checkTreeNode 11 72 9 [1,0,0,3,8,7,0,2,4,5] [] [] t49497 = true := by
  decide +kernel
def t49496 : CertTree := (.conflictDup 2 4 7 10)
theorem t49496_ok : checkTreeNode 11 72 9 [1,0,8,3,0,7,0,2,4,5] [] [] t49496 = true := by
  decide +kernel
def t49495 : CertTree := (.conflictDup 0 2 8 10)
theorem t49495_ok : checkTreeNode 11 72 9 [1,8,0,3,0,7,0,2,4,5] [] [] t49495 = true := by
  decide +kernel
def t49494 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49494_ok : checkTreeNode 11 72 9 [1,0,0,3,0,7,0,2,4,5] [8] [] t49494 = true := by
  decide +kernel
def t49493 : CertTree := (.conflictDup 2 4 6 8)
theorem t49493_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,8,2,4,5] [] [] t49493 = true := by
  decide +kernel
def t49492 : CertTree := (.advance 8 10 t83584)
theorem t49492_ok : checkTreeNode 11 72 9 [1,0,7,3,0,8,0,2,4,5] [] [] t49492 = true := by
  dsimp only [t49492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83584_ok]
  decide +kernel
def t49491 : CertTree := (.conflictDup 3 5 7 10)
theorem t49491_ok : checkTreeNode 11 72 9 [1,0,7,3,8,0,0,2,4,5] [] [] t49491 = true := by
  decide +kernel
def t49490 : CertTree := (.conflictDup 0 2 8 10)
theorem t49490_ok : checkTreeNode 11 72 9 [1,8,7,3,0,0,0,2,4,5] [] [] t49490 = true := by
  decide +kernel
def t49489 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t49489_ok : checkTreeNode 11 72 9 [1,0,7,3,0,0,0,2,4,5] [8] [] t49489 = true := by
  decide +kernel
def t49488 : CertTree := (.conflictDup 5 7 7 10)
theorem t49488_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,8,2,4,7] [] [] t49488 = true := by
  decide +kernel
def t49487 : CertTree := (.conflictDup 3 5 8 10)
theorem t49487_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,0,2,4,7] [] [] t49487 = true := by
  decide +kernel
def t49486 : CertTree := (.conflictDup 2 4 8 10)
theorem t49486_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,0,2,4,7] [] [] t49486 = true := by
  decide +kernel
def t49485 : CertTree := (.advance 0 2 t83583)
theorem t49485_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,0,2,4,7] [] [] t49485 = true := by
  dsimp only [t49485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83583_ok]
  decide +kernel
def t49484 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49484_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,0,2,4,7] [8] [] t49484 = true := by
  decide +kernel
def t49483 : CertTree := (.branch false t83578 [(2,t83579),(4,t83580),(6,t83581),(9,t83582)])
theorem t49483_ok : checkTreeNode 11 72 9 [1,7,0,3,0,5,0,2,4,0] [] [] t49483 = true := by
  dsimp only [t49483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83578_ok,t83579_ok,t83580_ok,t83581_ok,t83582_ok]
  decide +kernel
def t49482 : CertTree := (.branch false t83573 [(2,t83574),(4,t83575),(5,t83576),(8,t83577)])
theorem t49482_ok : checkTreeNode 11 72 9 [1,7,0,3,0,0,4,2,0,5] [] [] t49482 = true := by
  dsimp only [t49482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83573_ok,t83574_ok,t83575_ok,t83576_ok,t83577_ok]
  decide +kernel
def t49481 : CertTree := (.branch false t83569 [(1,t83570),(4,t83571),(6,t83572)])
theorem t49481_ok : checkTreeNode 11 72 9 [1,0,7,3,0,4,0,2,6,5] [] [] t49481 = true := by
  dsimp only [t49481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83569_ok,t83570_ok,t83571_ok,t83572_ok]
  decide +kernel
def t49480 : CertTree := (.branch false t83565 [(2,t83566),(4,t83567),(6,t83568)])
theorem t49480_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,0,2,8,5] [] [] t49480 = true := by
  dsimp only [t49480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83565_ok,t83566_ok,t83567_ok,t83568_ok]
  decide +kernel
def t49479 : CertTree := (.dual 13 [(1,p 0x54a4a0524e29262241482c418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t49479_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,8,2,0,5] [] [] t49479 = true := by
  decide +kernel
def t49478 : CertTree := (.branch false t83561 [(2,t83562),(6,t83563),(8,t83564)])
theorem t49478_ok : checkTreeNode 11 72 9 [1,6,0,3,8,4,0,2,0,5] [] [] t49478 = true := by
  dsimp only [t49478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83561_ok,t83562_ok,t83563_ok,t83564_ok]
  decide +kernel
def t49477 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49477_ok : checkTreeNode 11 72 9 [1,6,8,3,0,4,0,2,0,5] [] [] t49477 = true := by
  decide +kernel
def t49476 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49476_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,0,2,0,5] [8] [] t49476 = true := by
  decide +kernel
def t49475 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t49475_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,8,2,5,6] [] [] t49475 = true := by
  decide +kernel
def t49474 : CertTree := (.conflictDup 3 5 8 10)
theorem t49474_ok : checkTreeNode 11 72 9 [1,0,0,3,8,4,0,2,5,6] [] [] t49474 = true := by
  decide +kernel
def t49473 : CertTree := (.conflictDup 2 4 8 10)
theorem t49473_ok : checkTreeNode 11 72 9 [1,0,8,3,0,4,0,2,5,6] [] [] t49473 = true := by
  decide +kernel
def t49472 : CertTree := (.advance 0 2 t83560)
theorem t49472_ok : checkTreeNode 11 72 9 [1,8,0,3,0,4,0,2,5,6] [] [] t49472 = true := by
  dsimp only [t49472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83560_ok]
  decide +kernel
def t49471 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49471_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,0,2,5,6] [8] [] t49471 = true := by
  decide +kernel
def t49470 : CertTree := (.branch false t83556 [(2,t83557),(4,t83558),(6,t83559)])
theorem t49470_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,2,8,7] [] [] t49470 = true := by
  dsimp only [t49470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83556_ok,t83557_ok,t83558_ok,t83559_ok]
  decide +kernel
def t49469 : CertTree := (.dual 6 [(1,p 0x2a5250292722314824418820c2)] [])
theorem t49469_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,8,2,0,7] [] [] t49469 = true := by
  decide +kernel
def t49468 : CertTree := (.dual 9997 [(278,p 0x54a4a0a94730939449c834618830c2),(555,p 0x54a4a0a92730839441c834618830c2)] [])
theorem t49468_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,0,2,0,7] [] [] t49468 = true := by
  decide +kernel
def t49467 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49467_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,0,2,0,7] [] [] t49467 = true := by
  decide +kernel
def t49466 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49466_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,2,0,7] [8] [] t49466 = true := by
  decide +kernel
def t49465 : CertTree := (.advance 7 9 t83555)
theorem t49465_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,2,7,8] [] [] t49465 = true := by
  dsimp only [t49465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83555_ok]
  decide +kernel
def t49464 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t49464_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,8,2,7,0] [] [] t49464 = true := by
  decide +kernel
def t49463 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t49463_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,0,2,7,0] [] [] t49463 = true := by
  decide +kernel
def t49462 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49462_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,0,2,7,0] [] [] t49462 = true := by
  decide +kernel
def t49461 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49461_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,2,7,0] [8] [] t49461 = true := by
  decide +kernel
def t25166 : CertTree := (.conflictDup 6 8 8 10)
theorem t25166_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,7,2,4,5] [] [] t25166 = true := by
  decide +kernel
def t25165 : CertTree := (.branch false t49494 [(1,t49495),(2,t49496),(4,t49497),(6,t49498)])
theorem t25165_ok : checkTreeNode 11 72 8 [1,0,0,3,0,7,0,2,4,5] [] [] t25165 = true := by
  dsimp only [t25165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49494_ok,t49495_ok,t49496_ok,t49497_ok,t49498_ok]
  decide +kernel
def t25164 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t25164_ok : checkTreeNode 11 72 8 [1,0,0,3,7,0,0,2,4,5] [] [] t25164 = true := by
  decide +kernel
def t25163 : CertTree := (.branch false t49489 [(1,t49490),(4,t49491),(5,t49492),(6,t49493)])
theorem t25163_ok : checkTreeNode 11 72 8 [1,0,7,3,0,0,0,2,4,5] [] [] t25163 = true := by
  dsimp only [t25163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49489_ok,t49490_ok,t49491_ok,t49492_ok,t49493_ok]
  decide +kernel
def t25162 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6),(1,p 0x318c)] [])
theorem t25162_ok : checkTreeNode 11 72 8 [1,7,0,3,0,0,0,2,4,5] [] [] t25162 = true := by
  decide +kernel
def t25161 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t25161_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,0,2,4,5] [7] [] t25161 = true := by
  decide +kernel
def t25160 : CertTree := (.branch false t49484 [(1,t49485),(2,t49486),(4,t49487),(6,t49488)])
theorem t25160_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,2,4,7] [] [] t25160 = true := by
  dsimp only [t25160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49484_ok,t49485_ok,t49486_ok,t49487_ok,t49488_ok]
  decide +kernel
def t25159 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t25159_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,7,2,4,0] [] [] t25159 = true := by
  decide +kernel
def t25158 : CertTree := (.dual 10004 [(667,p 0x15294914a41528e612728939069a3082),(666,p 0x15294914a40739c48a1082),(334,p 0xa94a48a52048a1082),(666,p 0x1529490a1082)] [])
theorem t25158_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,0,2,4,0] [] [] t25158 = true := by
  decide +kernel
def t25157 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t25157_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,0,2,4,0] [] [] t25157 = true := by
  decide +kernel
def t25156 : CertTree := (.advance 0 2 t49483)
theorem t25156_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,0,2,4,0] [] [] t25156 = true := by
  dsimp only [t25156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49483_ok]
  decide +kernel
def t25155 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t25155_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,2,4,0] [7] [] t25155 = true := by
  decide +kernel
def t25154 : CertTree := (.dual 9999 [(769,p 0x133c62905922082),(769,p 0x1134529048a1082),(1539,p 0xd2c529048a1082)] [])
theorem t25154_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,4,2,7,5] [] [] t25154 = true := by
  decide +kernel
def t25153 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t25153_ok : checkTreeNode 11 72 8 [1,0,0,3,0,7,4,2,0,5] [] [] t25153 = true := by
  decide +kernel
def t25152 : CertTree := (.dual 10002 [(968,p 0xa94940a49c99062883105962882),(322,p 0x15292812938631848a1082),(645,p 0x4c94a038a1082),(162,p 0x1325280a1082)] [])
theorem t25152_ok : checkTreeNode 11 72 8 [1,0,0,3,7,0,4,2,0,5] [] [] t25152 = true := by
  decide +kernel
def t25151 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t25151_ok : checkTreeNode 11 72 8 [1,0,7,3,0,0,4,2,0,5] [] [] t25151 = true := by
  decide +kernel
def t25150 : CertTree := (.advance 0 2 t49482)
theorem t25150_ok : checkTreeNode 11 72 8 [1,7,0,3,0,0,4,2,0,5] [] [] t25150 = true := by
  dsimp only [t25150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49482_ok]
  decide +kernel
def t25149 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t25149_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,4,2,0,5] [7] [] t25149 = true := by
  decide +kernel
def t25148 : CertTree := (.conflictDup 5 7 8 10)
theorem t25148_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,7,2,6,5] [] [] t25148 = true := by
  decide +kernel
def t25147 : CertTree := (.conflictDup 4 6 8 10)
theorem t25147_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,0,2,6,5] [] [] t25147 = true := by
  decide +kernel
def t25146 : CertTree := (.advance 7 9 t49481)
theorem t25146_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,0,2,6,5] [] [] t25146 = true := by
  dsimp only [t25146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49481_ok]
  decide +kernel
def t25145 : CertTree := (.conflictDup 0 2 7 9)
theorem t25145_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,0,2,6,5] [] [] t25145 = true := by
  decide +kernel
def t25144 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25144_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,0,2,6,5] [7] [] t25144 = true := by
  decide +kernel
def t25143 : CertTree := (.conflictDup 3 5 7 9)
theorem t25143_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,0,2,7,5] [] [] t25143 = true := by
  decide +kernel
def t25142 : CertTree := (.conflictDup 3 5 6 8)
theorem t25142_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,7,2,0,5] [] [] t25142 = true := by
  decide +kernel
def t25141 : CertTree := (.conflictDup 2 4 4 6)
theorem t25141_ok : checkTreeNode 11 72 8 [1,0,7,3,6,4,0,2,0,5] [] [] t25141 = true := by
  decide +kernel
def t25140 : CertTree := (.dual 9999 [(417,p 0x54a4a0a94730939441c834618830c2),(416,p 0x54a4a0a92730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t25140_ok : checkTreeNode 11 72 8 [1,7,0,3,6,4,0,2,0,5] [] [] t25140 = true := by
  decide +kernel
def t25139 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25139_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,0,2,0,5] [7] [] t25139 = true := by
  decide +kernel
def t25138 : CertTree := (.branch false t49476 [(2,t49477),(4,t49478),(6,t49479),(8,t49480)])
theorem t25138_ok : checkTreeNode 11 72 8 [1,6,0,3,0,4,0,2,0,5] [] [] t25138 = true := by
  dsimp only [t25138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49476_ok,t49477_ok,t49478_ok,t49479_ok,t49480_ok]
  decide +kernel
def t25137 : CertTree := (.branch false t49471 [(1,t49472),(2,t49473),(4,t49474),(6,t49475)])
theorem t25137_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,0,2,5,6] [] [] t25137 = true := by
  dsimp only [t25137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49471_ok,t49472_ok,t49473_ok,t49474_ok,t49475_ok]
  decide +kernel
def t25136 : CertTree := (.branch false t49466 [(2,t49467),(4,t49468),(6,t49469),(8,t49470)])
theorem t25136_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,2,0,7] [] [] t25136 = true := by
  dsimp only [t25136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49466_ok,t49467_ok,t49468_ok,t49469_ok,t49470_ok]
  decide +kernel
def t25135 : CertTree := (.branch false t49461 [(2,t49462),(4,t49463),(6,t49464),(9,t49465)])
theorem t25135_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,2,7,0] [] [] t25135 = true := by
  dsimp only [t25135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49461_ok,t49462_ok,t49463_ok,t49464_ok,t49465_ok]
  decide +kernel
def t25134 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t25134_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,7,2,0,0] [] [] t25134 = true := by
  decide +kernel
def t25133 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25133_ok : checkTreeNode 11 72 8 [1,5,0,3,7,4,0,2,0,0] [] [] t25133 = true := by
  decide +kernel
def t25132 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t25132_ok : checkTreeNode 11 72 8 [1,5,7,3,0,4,0,2,0,0] [] [] t25132 = true := by
  decide +kernel
def t25131 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t25131_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,2,0,0] [7] [] t25131 = true := by
  decide +kernel
def t10146 : CertTree := (.branch false t25161 [(1,t25162),(2,t25163),(4,t25164),(5,t25165),(6,t25166)])
theorem t10146_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,0,2,4,5] [] [] t10146 = true := by
  dsimp only [t10146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25161_ok,t25162_ok,t25163_ok,t25164_ok,t25165_ok,t25166_ok]
  decide +kernel
def t10145 : CertTree := (.branch false t25155 [(1,t25156),(2,t25157),(4,t25158),(6,t25159),(9,t25160)])
theorem t10145_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,2,4,0] [] [] t10145 = true := by
  dsimp only [t10145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25155_ok,t25156_ok,t25157_ok,t25158_ok,t25159_ok,t25160_ok]
  decide +kernel
def t10144 : CertTree := (.branch false t25149 [(1,t25150),(2,t25151),(4,t25152),(5,t25153),(8,t25154)])
theorem t10144_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,2,0,5] [] [] t10144 = true := by
  dsimp only [t10144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25149_ok,t25150_ok,t25151_ok,t25152_ok,t25153_ok,t25154_ok]
  decide +kernel
def t10143 : CertTree := (.branch false t25144 [(1,t25145),(2,t25146),(4,t25147),(6,t25148)])
theorem t10143_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,2,6,5] [] [] t10143 = true := by
  dsimp only [t10143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25144_ok,t25145_ok,t25146_ok,t25147_ok,t25148_ok]
  decide +kernel
def t10142 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10142_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,6,2,0,5] [] [] t10142 = true := by
  decide +kernel
def t10141 : CertTree := (.branch false t25139 [(1,t25140),(2,t25141),(6,t25142),(8,t25143)])
theorem t10141_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,0,2,0,5] [] [] t10141 = true := by
  dsimp only [t10141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25139_ok,t25140_ok,t25141_ok,t25142_ok,t25143_ok]
  decide +kernel
def t10140 : CertTree := (.dual 6 [(1,p 0xa94941324e61a314818a3122082)] [])
theorem t10140_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,0,2,0,5] [] [] t10140 = true := by
  decide +kernel
def t10139 : CertTree := (.advance 0 2 t25138)
theorem t10139_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,0,2,0,5] [] [] t10139 = true := by
  dsimp only [t10139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25138_ok]
  decide +kernel
def t10138 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t10138_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,2,0,5] [6] [] t10138 = true := by
  decide +kernel
def t10137 : CertTree := (.advance 7 9 t25137)
theorem t10137_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,2,5,6] [] [] t10137 = true := by
  dsimp only [t10137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25137_ok]
  decide +kernel
def t10136 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10136_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,6,2,5,0] [] [] t10136 = true := by
  decide +kernel
def t10135 : CertTree := (.dual 9998 [(714,p 0x15294914a41528e614728839069a3082),(1429,p 0xa52838a1082)] [])
theorem t10135_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,0,2,5,0] [] [] t10135 = true := by
  decide +kernel
def t10134 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10134_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,0,2,5,0] [] [] t10134 = true := by
  decide +kernel
def t10133 : CertTree := (.conflictDup 0 2 7 9)
theorem t10133_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,0,2,5,0] [] [] t10133 = true := by
  decide +kernel
def t10132 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10132_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,2,5,0] [6] [] t10132 = true := by
  decide +kernel
def t10131 : CertTree := (.branch false t25131 [(2,t25132),(4,t25133),(6,t25134),(8,t25135),(9,t25136)])
theorem t10131_ok : checkTreeNode 11 72 7 [1,5,0,3,0,4,0,2,0,0] [] [] t10131 = true := by
  dsimp only [t10131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25131_ok,t25132_ok,t25133_ok,t25134_ok,t25135_ok,t25136_ok]
  decide +kernel
def t10130 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t10130_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,0,2,6,5] [] [] t10130 = true := by
  decide +kernel
def t10129 : CertTree := (.dual 10003 [(1042,p 0xa94940a49c89062883105962882),(625,p 0x15292812938631838a1082),(208,p 0x1525280a1082)] [])
theorem t10129_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,6,2,0,5] [] [] t10129 = true := by
  decide +kernel
def t10128 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t10128_ok : checkTreeNode 11 72 7 [1,0,0,3,4,6,0,2,0,5] [] [] t10128 = true := by
  decide +kernel
def t10127 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t10127_ok : checkTreeNode 11 72 7 [1,0,6,3,4,0,0,2,0,5] [] [] t10127 = true := by
  decide +kernel
def t10126 : CertTree := (.conflictDup 0 2 3 5)
theorem t10126_ok : checkTreeNode 11 72 7 [1,6,0,3,4,0,0,2,0,5] [] [] t10126 = true := by
  decide +kernel
def t10125 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t10125_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,0,2,0,5] [6] [] t10125 = true := by
  decide +kernel
def t3168 : CertTree := (.advance 7 9 t10146)
theorem t3168_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,2,4,5] [] [] t3168 = true := by
  dsimp only [t3168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10146_ok]
  decide +kernel
def t3167 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t3167_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,5,2,4,0] [] [] t3167 = true := by
  decide +kernel
def t3166 : CertTree := (.advance 7 9 t10145)
theorem t3166_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,0,2,4,0] [] [] t3166 = true := by
  dsimp only [t3166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10145_ok]
  decide +kernel
def t3165 : CertTree := (.dual 10000 [(357,p 0x2a529229482a99262883106962882),(357,p 0x2a529229482668c628631058e1882),(2322,p 0x15294914a41134631448a1082),(535,p 0x294a0a1082)] [])
theorem t3165_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,0,2,4,0] [] [] t3165 = true := by
  decide +kernel
def t3164 : CertTree := (.dual 10002 [(833,p 0x2a529229482a89e314818a3122082),(834,p 0x2a529229482689a314814a3122082),(416,p 0x5294)] [])
theorem t3164_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,0,2,4,0] [] [] t3164 = true := by
  decide +kernel
def t3163 : CertTree := (.conflictDup 0 2 7 9)
theorem t3163_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,0,2,4,0] [] [] t3163 = true := by
  decide +kernel
def t3162 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t3162_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,2,4,0] [5] [] t3162 = true := by
  decide +kernel
def t3161 : CertTree := (.advance 6 8 t10144)
theorem t3161_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,2,0,5] [] [] t3161 = true := by
  dsimp only [t3161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10144_ok]
  decide +kernel
def t3160 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t3160_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,2,5,0] [] [] t3160 = true := by
  decide +kernel
def t3159 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t3159_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,4,2,0,0] [] [] t3159 = true := by
  decide +kernel
def t3158 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3158_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,4,2,0,0] [] [] t3158 = true := by
  decide +kernel
def t3157 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c89e314818a3122082),(834,p 0x2aa94940949c89a314814a3122082),(416,p 0xaa64a50)] [])
theorem t3157_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,4,2,0,0] [] [] t3157 = true := by
  decide +kernel
def t3156 : CertTree := (.conflictDup 0 2 6 8)
theorem t3156_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,4,2,0,0] [] [] t3156 = true := by
  decide +kernel
def t3155 : CertTree := (.dual 30 [(1,p 0x55529281493954472906962882),(2,p 0x55529281493913c62905922082),(2,p 0x2aa94940f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t3155_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,2,0,0] [5] [] t3155 = true := by
  decide +kernel
def t3154 : CertTree := (.branch false t10138 [(1,t10139),(2,t10140),(4,t10141),(6,t10142),(8,t10143)])
theorem t3154_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,2,0,5] [] [] t3154 = true := by
  dsimp only [t3154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10138_ok,t10139_ok,t10140_ok,t10141_ok,t10142_ok,t10143_ok]
  decide +kernel
def t3153 : CertTree := (.branch false t10132 [(1,t10133),(2,t10134),(4,t10135),(6,t10136),(9,t10137)])
theorem t3153_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,2,5,0] [] [] t3153 = true := by
  dsimp only [t3153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10132_ok,t10133_ok,t10134_ok,t10135_ok,t10136_ok,t10137_ok]
  decide +kernel
def t3152 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t3152_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,5,2,0,0] [] [] t3152 = true := by
  decide +kernel
def t3151 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t3151_ok : checkTreeNode 11 72 6 [1,0,0,3,5,4,0,2,0,0] [] [] t3151 = true := by
  decide +kernel
def t3150 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t3150_ok : checkTreeNode 11 72 6 [1,0,5,3,0,4,0,2,0,0] [] [] t3150 = true := by
  decide +kernel
def t3149 : CertTree := (.advance 0 2 t10131)
theorem t3149_ok : checkTreeNode 11 72 6 [1,5,0,3,0,4,0,2,0,0] [] [] t3149 = true := by
  dsimp only [t3149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10131_ok]
  decide +kernel
def t3148 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t3148_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,2,0,0] [5] [] t3148 = true := by
  decide +kernel
def t3147 : CertTree := (.branch false t10125 [(1,t10126),(2,t10127),(5,t10128),(6,t10129),(8,t10130)])
theorem t3147_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,2,0,5] [] [] t3147 = true := by
  dsimp only [t3147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10125_ok,t10126_ok,t10127_ok,t10128_ok,t10129_ok,t10130_ok]
  decide +kernel
def t3146 : CertTree := (.conflictDup 3 5 7 9)
theorem t3146_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,2,5,0] [] [] t3146 = true := by
  decide +kernel
def t3145 : CertTree := (.conflictDup 3 5 6 8)
theorem t3145_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,5,2,0,0] [] [] t3145 = true := by
  decide +kernel
def t3144 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t3144_ok : checkTreeNode 11 72 6 [1,0,0,3,4,5,0,2,0,0] [] [] t3144 = true := by
  decide +kernel
def t3143 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418818c3162882),(144,p 0x1554a4a099a318a18c4162882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3143_ok : checkTreeNode 11 72 6 [1,0,5,3,4,0,0,2,0,0] [] [] t3143 = true := by
  decide +kernel
def t3142 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418834518828c2),(144,p 0x2aa94941334631431882c518828c2),(943,p 0xaa64a50),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3142_ok : checkTreeNode 11 72 6 [1,5,0,3,4,0,0,2,0,0] [] [] t3142 = true := by
  decide +kernel
def t3141 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873106962882),(2,p 0x55529282a88e62863105922082),(2,p 0x2aa94940f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t3141_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,2,0,0] [5] [] t3141 = true := by
  decide +kernel
def t691 : CertTree := (.branch false t3162 [(1,t3163),(2,t3164),(4,t3165),(5,t3166),(6,t3167),(9,t3168)])
theorem t691_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,0,2,4,0] [] [] t691 = true := by
  dsimp only [t691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3162_ok,t3163_ok,t3164_ok,t3165_ok,t3166_ok,t3167_ok,t3168_ok]
  decide +kernel
def t690 : CertTree := (.branch false t3155 [(1,t3156),(2,t3157),(4,t3158),(5,t3159),(8,t3160),(9,t3161)])
theorem t690_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,4,2,0,0] [] [] t690 = true := by
  dsimp only [t690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3155_ok,t3156_ok,t3157_ok,t3158_ok,t3159_ok,t3160_ok,t3161_ok]
  decide +kernel
def t689 : CertTree := (.branch false t3148 [(1,t3149),(2,t3150),(4,t3151),(6,t3152),(8,t3153),(9,t3154)])
theorem t689_ok : checkTreeNode 11 72 5 [1,0,0,3,0,4,0,2,0,0] [] [] t689 = true := by
  dsimp only [t689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3148_ok,t3149_ok,t3150_ok,t3151_ok,t3152_ok,t3153_ok,t3154_ok]
  decide +kernel
def t688 : CertTree := (.branch false t3141 [(1,t3142),(2,t3143),(5,t3144),(6,t3145),(8,t3146),(9,t3147)])
theorem t688_ok : checkTreeNode 11 72 5 [1,0,0,3,4,0,0,2,0,0] [] [] t688 = true := by
  dsimp only [t688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3141_ok,t3142_ok,t3143_ok,t3144_ok,t3145_ok,t3146_ok,t3147_ok]
  decide +kernel
end Pure11L72
