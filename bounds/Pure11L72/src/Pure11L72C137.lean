import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228840 : CertTree := (.conflictDup 1 5 5 10)
theorem t228840_ok : checkTreeNode 11 72 17 [1,4,16,3,11,9,10,2,6,7] [] [] t228840 = true := by
  decide +kernel
def t228839 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228839_ok : checkTreeNode 11 72 17 [1,4,0,3,11,9,10,2,6,7] [16] [] t228839 = true := by
  decide +kernel
def t226431 : CertTree := (.branch false t228839 [(2,t228840)])
theorem t226431_ok : checkTreeNode 11 72 16 [1,4,0,3,11,9,10,2,6,7] [] [] t226431 = true := by
  dsimp only [t226431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228839_ok,t228840_ok]
  decide +kernel
def t221628 : CertTree := (.conflictDup 3 6 6 10)
theorem t221628_ok : checkTreeNode 11 72 15 [1,4,0,3,8,14,10,2,7,6] [] [] t221628 = true := by
  decide +kernel
def t221627 : CertTree := (.conflictDup 2 5 6 10)
theorem t221627_ok : checkTreeNode 11 72 15 [1,4,14,3,8,0,10,2,7,6] [] [] t221627 = true := by
  decide +kernel
def t221626 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221626_ok : checkTreeNode 11 72 15 [1,4,0,3,8,0,10,2,7,6] [14] [] t221626 = true := by
  decide +kernel
def t221625 : CertTree := (.conflictDup 1 3 7 10)
theorem t221625_ok : checkTreeNode 11 72 15 [1,4,14,3,8,13,7,2,10,6] [] [] t221625 = true := by
  decide +kernel
def t221624 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221624_ok : checkTreeNode 11 72 15 [1,4,0,3,8,13,7,2,10,6] [14] [] t221624 = true := by
  decide +kernel
def t221623 : CertTree := (.advance 7 10 t226431)
theorem t221623_ok : checkTreeNode 11 72 15 [1,4,0,3,11,9,10,2,6,7] [] [] t221623 = true := by
  dsimp only [t221623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226431_ok]
  decide +kernel
def t210591 : CertTree := (.branch false t221626 [(2,t221627),(5,t221628)])
theorem t210591_ok : checkTreeNode 11 72 14 [1,4,0,3,8,0,10,2,7,6] [] [] t210591 = true := by
  dsimp only [t210591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221626_ok,t221627_ok,t221628_ok]
  decide +kernel
def t210590 : CertTree := (.branch false t221624 [(2,t221625)])
theorem t210590_ok : checkTreeNode 11 72 14 [1,4,0,3,8,13,7,2,10,6] [] [] t210590 = true := by
  dsimp only [t210590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221624_ok,t221625_ok]
  decide +kernel
def t210589 : CertTree := (.conflictDup 2 4 8 10)
theorem t210589_ok : checkTreeNode 11 72 14 [1,4,13,3,8,0,7,2,10,6] [] [] t210589 = true := by
  decide +kernel
def t210588 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210588_ok : checkTreeNode 11 72 14 [1,4,0,3,8,0,7,2,10,6] [13] [] t210588 = true := by
  decide +kernel
def t210587 : CertTree := (.advance 3 5 t221623)
theorem t210587_ok : checkTreeNode 11 72 14 [1,4,0,3,11,9,10,2,6,7] [] [] t210587 = true := by
  dsimp only [t210587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221623_ok]
  decide +kernel
def t210586 : CertTree := (.conflictDup 1 3 7 10)
theorem t210586_ok : checkTreeNode 11 72 14 [1,4,13,3,7,11,12,2,6,9] [] [] t210586 = true := by
  decide +kernel
def t210585 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210585_ok : checkTreeNode 11 72 14 [1,4,0,3,7,11,12,2,6,9] [13] [] t210585 = true := by
  decide +kernel
def t189161 : CertTree := (.conflictDup 3 5 7 10)
theorem t189161_ok : checkTreeNode 11 72 13 [1,4,0,3,12,11,8,2,7,6] [] [] t189161 = true := by
  decide +kernel
def t189160 : CertTree := (.conflictDup 2 4 7 10)
theorem t189160_ok : checkTreeNode 11 72 13 [1,4,12,3,0,11,8,2,7,6] [] [] t189160 = true := by
  decide +kernel
def t189159 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189159_ok : checkTreeNode 11 72 13 [1,4,0,3,0,11,8,2,7,6] [12] [] t189159 = true := by
  decide +kernel
def t189158 : CertTree := (.conflictDup 4 6 6 10)
theorem t189158_ok : checkTreeNode 11 72 13 [1,4,0,3,11,12,8,2,7,6] [] [] t189158 = true := by
  decide +kernel
def t189157 : CertTree := (.conflictDup 2 4 7 10)
theorem t189157_ok : checkTreeNode 11 72 13 [1,4,12,3,11,0,8,2,7,6] [] [] t189157 = true := by
  decide +kernel
def t189156 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189156_ok : checkTreeNode 11 72 13 [1,4,0,3,11,0,8,2,7,6] [12] [] t189156 = true := by
  decide +kernel
def t189155 : CertTree := (.advance 8 10 t210591)
theorem t189155_ok : checkTreeNode 11 72 13 [1,4,0,3,8,0,10,2,7,6] [] [] t189155 = true := by
  dsimp only [t189155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210591_ok]
  decide +kernel
def t189154 : CertTree := (.conflictDup 3 6 6 9)
theorem t189154_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,12,2,7,6] [] [] t189154 = true := by
  decide +kernel
def t189153 : CertTree := (.conflictDup 2 4 7 10)
theorem t189153_ok : checkTreeNode 11 72 13 [1,4,12,3,8,10,0,2,7,6] [] [] t189153 = true := by
  decide +kernel
def t189152 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189152_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,0,2,7,6] [12] [] t189152 = true := by
  decide +kernel
def t189151 : CertTree := (.conflictDup 4 6 6 10)
theorem t189151_ok : checkTreeNode 11 72 13 [1,4,0,3,12,11,7,2,8,6] [] [] t189151 = true := by
  decide +kernel
def t189150 : CertTree := (.conflictDup 1 3 7 10)
theorem t189150_ok : checkTreeNode 11 72 13 [1,4,12,3,0,11,7,2,8,6] [] [] t189150 = true := by
  decide +kernel
def t189149 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189149_ok : checkTreeNode 11 72 13 [1,4,0,3,0,11,7,2,8,6] [12] [] t189149 = true := by
  decide +kernel
def t189148 : CertTree := (.branch false t210588 [(2,t210589),(5,t210590)])
theorem t189148_ok : checkTreeNode 11 72 13 [1,4,0,3,8,0,7,2,10,6] [] [] t189148 = true := by
  dsimp only [t189148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210588_ok,t210589_ok,t210590_ok]
  decide +kernel
def t189147 : CertTree := (.advance 8 10 t210587)
theorem t189147_ok : checkTreeNode 11 72 13 [1,4,0,3,11,9,10,2,6,7] [] [] t189147 = true := by
  dsimp only [t189147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210587_ok]
  decide +kernel
def t189146 : CertTree := (.conflictDup 4 6 6 9)
theorem t189146_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,11,2,6,9] [] [] t189146 = true := by
  decide +kernel
def t189145 : CertTree := (.conflictDup 2 4 8 10)
theorem t189145_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,11,2,6,9] [] [] t189145 = true := by
  decide +kernel
def t189144 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189144_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,11,2,6,9] [12] [] t189144 = true := by
  decide +kernel
def t189143 : CertTree := (.branch false t210585 [(2,t210586)])
theorem t189143_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,12,2,6,9] [] [] t189143 = true := by
  dsimp only [t189143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210585_ok,t210586_ok]
  decide +kernel
def t189142 : CertTree := (.conflictDup 2 4 8 10)
theorem t189142_ok : checkTreeNode 11 72 13 [1,4,12,3,7,11,0,2,6,9] [] [] t189142 = true := by
  decide +kernel
def t189141 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189141_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,0,2,6,9] [12] [] t189141 = true := by
  decide +kernel
def t189140 : CertTree := (.conflictDup 5 7 7 10)
theorem t189140_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,6,2,9,7] [] [] t189140 = true := by
  decide +kernel
def t189139 : CertTree := (.conflictDup 1 3 8 10)
theorem t189139_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,6,2,9,7] [] [] t189139 = true := by
  decide +kernel
def t189138 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189138_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,6,2,9,7] [12] [] t189138 = true := by
  decide +kernel
def t189137 : CertTree := (.conflictDup 3 6 6 9)
theorem t189137_ok : checkTreeNode 11 72 13 [1,4,0,3,6,12,11,2,8,7] [] [] t189137 = true := by
  decide +kernel
def t189136 : CertTree := (.conflictDup 2 4 8 10)
theorem t189136_ok : checkTreeNode 11 72 13 [1,4,12,3,6,0,11,2,8,7] [] [] t189136 = true := by
  decide +kernel
def t189135 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189135_ok : checkTreeNode 11 72 13 [1,4,0,3,6,0,11,2,8,7] [12] [] t189135 = true := by
  decide +kernel
def t158956 : CertTree := (.branch false t189159 [(2,t189160),(4,t189161)])
theorem t158956_ok : checkTreeNode 11 72 12 [1,4,0,3,0,11,8,2,7,6] [] [] t158956 = true := by
  dsimp only [t158956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189159_ok,t189160_ok,t189161_ok]
  decide +kernel
def t158955 : CertTree := (.branch false t189156 [(2,t189157),(5,t189158)])
theorem t158955_ok : checkTreeNode 11 72 12 [1,4,0,3,11,0,8,2,7,6] [] [] t158955 = true := by
  dsimp only [t158955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189156_ok,t189157_ok,t189158_ok]
  decide +kernel
def t158954 : CertTree := (.conflictDup 1 3 7 10)
theorem t158954_ok : checkTreeNode 11 72 12 [1,4,11,3,0,0,8,2,7,6] [] [] t158954 = true := by
  decide +kernel
def t158953 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158953_ok : checkTreeNode 11 72 12 [1,4,0,3,0,0,8,2,7,6] [11] [] t158953 = true := by
  decide +kernel
def t158952 : CertTree := (.conflictDup 4 6 6 9)
theorem t158952_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,10,2,7,6] [] [] t158952 = true := by
  decide +kernel
def t158951 : CertTree := (.conflictDup 1 3 7 10)
theorem t158951_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,10,2,7,6] [] [] t158951 = true := by
  decide +kernel
def t158950 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158950_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,10,2,7,6] [11] [] t158950 = true := by
  decide +kernel
def t158949 : CertTree := (.advance 6 8 t189155)
theorem t158949_ok : checkTreeNode 11 72 12 [1,4,0,3,8,0,10,2,7,6] [] [] t158949 = true := by
  dsimp only [t158949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189155_ok]
  decide +kernel
def t158948 : CertTree := (.branch false t189152 [(2,t189153),(6,t189154)])
theorem t158948_ok : checkTreeNode 11 72 12 [1,4,0,3,8,10,0,2,7,6] [] [] t158948 = true := by
  dsimp only [t158948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189152_ok,t189153_ok,t189154_ok]
  decide +kernel
def t158947 : CertTree := (.branch false t189149 [(2,t189150),(4,t189151)])
theorem t158947_ok : checkTreeNode 11 72 12 [1,4,0,3,0,11,7,2,8,6] [] [] t158947 = true := by
  dsimp only [t158947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189149_ok,t189150_ok,t189151_ok]
  decide +kernel
def t158946 : CertTree := (.conflictDup 3 5 8 10)
theorem t158946_ok : checkTreeNode 11 72 12 [1,4,0,3,11,0,7,2,8,6] [] [] t158946 = true := by
  decide +kernel
def t158945 : CertTree := (.conflictDup 2 4 8 10)
theorem t158945_ok : checkTreeNode 11 72 12 [1,4,11,3,0,0,7,2,8,6] [] [] t158945 = true := by
  decide +kernel
def t158944 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158944_ok : checkTreeNode 11 72 12 [1,4,0,3,0,0,7,2,8,6] [11] [] t158944 = true := by
  decide +kernel
def t158943 : CertTree := (.conflictDup 4 6 6 9)
theorem t158943_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,7,2,10,6] [] [] t158943 = true := by
  decide +kernel
def t158942 : CertTree := (.conflictDup 0 3 8 10)
theorem t158942_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,7,2,10,6] [] [] t158942 = true := by
  decide +kernel
def t158941 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158941_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,7,2,10,6] [11] [] t158941 = true := by
  decide +kernel
def t158940 : CertTree := (.advance 7 9 t189148)
theorem t158940_ok : checkTreeNode 11 72 12 [1,4,0,3,8,0,7,2,10,6] [] [] t158940 = true := by
  dsimp only [t158940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189148_ok]
  decide +kernel
def t158939 : CertTree := (.advance 6 8 t189147)
theorem t158939_ok : checkTreeNode 11 72 12 [1,4,0,3,11,9,10,2,6,7] [] [] t158939 = true := by
  dsimp only [t158939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189147_ok]
  decide +kernel
def t158938 : CertTree := (.conflictDup 1 3 7 10)
theorem t158938_ok : checkTreeNode 11 72 12 [1,4,11,3,0,9,10,2,6,7] [] [] t158938 = true := by
  decide +kernel
def t158937 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158937_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,10,2,6,7] [11] [] t158937 = true := by
  decide +kernel
def t158936 : CertTree := (.conflictDup 6 8 8 10)
theorem t158936_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,11,2,6,7] [] [] t158936 = true := by
  decide +kernel
def t158935 : CertTree := (.conflictDup 1 3 7 10)
theorem t158935_ok : checkTreeNode 11 72 12 [1,4,11,3,9,10,0,2,6,7] [] [] t158935 = true := by
  decide +kernel
def t158934 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158934_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,0,2,6,7] [11] [] t158934 = true := by
  decide +kernel
def t158933 : CertTree := (.branch false t189144 [(2,t189145),(5,t189146)])
theorem t158933_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,11,2,6,9] [] [] t158933 = true := by
  dsimp only [t158933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189144_ok,t189145_ok,t189146_ok]
  decide +kernel
def t158932 : CertTree := (.branch false t189141 [(2,t189142),(6,t189143)])
theorem t158932_ok : checkTreeNode 11 72 12 [1,4,0,3,7,11,0,2,6,9] [] [] t158932 = true := by
  dsimp only [t158932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189141_ok,t189142_ok,t189143_ok]
  decide +kernel
def t158931 : CertTree := (.conflictDup 1 3 8 10)
theorem t158931_ok : checkTreeNode 11 72 12 [1,4,11,3,7,0,0,2,6,9] [] [] t158931 = true := by
  decide +kernel
def t158930 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t158930_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,0,2,6,9] [11] [] t158930 = true := by
  decide +kernel
def t158929 : CertTree := (.branch false t189138 [(2,t189139),(5,t189140)])
theorem t158929_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,6,2,9,7] [] [] t158929 = true := by
  dsimp only [t158929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189138_ok,t189139_ok,t189140_ok]
  decide +kernel
def t158928 : CertTree := (.conflictDup 5 7 7 10)
theorem t158928_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,11,2,7,8] [] [] t158928 = true := by
  decide +kernel
def t158927 : CertTree := (.conflictDup 1 3 8 10)
theorem t158927_ok : checkTreeNode 11 72 12 [1,4,11,3,10,6,0,2,7,8] [] [] t158927 = true := by
  decide +kernel
def t158926 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158926_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,0,2,7,8] [11] [] t158926 = true := by
  decide +kernel
def t158925 : CertTree := (.branch false t189135 [(2,t189136),(5,t189137)])
theorem t158925_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,11,2,8,7] [] [] t158925 = true := by
  dsimp only [t158925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189135_ok,t189136_ok,t189137_ok]
  decide +kernel
def t158924 : CertTree := (.conflictDup 4 6 7 10)
theorem t158924_ok : checkTreeNode 11 72 12 [1,4,0,3,6,11,0,2,8,7] [] [] t158924 = true := by
  decide +kernel
def t158923 : CertTree := (.conflictDup 1 3 8 10)
theorem t158923_ok : checkTreeNode 11 72 12 [1,4,11,3,6,0,0,2,8,7] [] [] t158923 = true := by
  decide +kernel
def t158922 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t158922_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,0,2,8,7] [11] [] t158922 = true := by
  decide +kernel
def t122235 : CertTree := (.branch false t158953 [(2,t158954),(4,t158955),(5,t158956)])
theorem t122235_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,8,2,7,6] [] [] t122235 = true := by
  dsimp only [t122235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158953_ok,t158954_ok,t158955_ok,t158956_ok]
  decide +kernel
def t122234 : CertTree := (.branch false t158950 [(2,t158951),(4,t158952)])
theorem t122234_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,10,2,7,6] [] [] t122234 = true := by
  dsimp only [t122234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158950_ok,t158951_ok,t158952_ok]
  decide +kernel
def t122233 : CertTree := (.conflictDup 3 5 8 10)
theorem t122233_ok : checkTreeNode 11 72 11 [1,4,0,3,10,8,0,2,7,6] [] [] t122233 = true := by
  decide +kernel
def t122232 : CertTree := (.conflictDup 2 4 8 10)
theorem t122232_ok : checkTreeNode 11 72 11 [1,4,10,3,0,8,0,2,7,6] [] [] t122232 = true := by
  decide +kernel
def t122231 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122231_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,0,2,7,6] [10] [] t122231 = true := by
  decide +kernel
def t122230 : CertTree := (.advance 3 5 t158949)
theorem t122230_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,10,2,7,6] [] [] t122230 = true := by
  dsimp only [t122230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158949_ok]
  decide +kernel
def t122229 : CertTree := (.advance 3 5 t158948)
theorem t122229_ok : checkTreeNode 11 72 11 [1,4,0,3,8,10,0,2,7,6] [] [] t122229 = true := by
  dsimp only [t122229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158948_ok]
  decide +kernel
def t122228 : CertTree := (.conflictDup 2 4 8 10)
theorem t122228_ok : checkTreeNode 11 72 11 [1,4,10,3,8,0,0,2,7,6] [] [] t122228 = true := by
  decide +kernel
def t122227 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122227_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,0,2,7,6] [10] [] t122227 = true := by
  decide +kernel
def t122226 : CertTree := (.branch false t158944 [(2,t158945),(4,t158946),(5,t158947)])
theorem t122226_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,7,2,8,6] [] [] t122226 = true := by
  dsimp only [t122226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158944_ok,t158945_ok,t158946_ok,t158947_ok]
  decide +kernel
def t122225 : CertTree := (.branch false t158941 [(2,t158942),(4,t158943)])
theorem t122225_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,7,2,10,6] [] [] t122225 = true := by
  dsimp only [t122225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158941_ok,t158942_ok,t158943_ok]
  decide +kernel
def t122224 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t122224_ok : checkTreeNode 11 72 11 [1,4,0,3,10,8,7,2,0,6] [] [] t122224 = true := by
  decide +kernel
def t122223 : CertTree := (.conflictDup 1 4 5 8)
theorem t122223_ok : checkTreeNode 11 72 11 [1,4,10,3,0,8,7,2,0,6] [] [] t122223 = true := by
  decide +kernel
def t122222 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122222_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,7,2,0,6] [10] [] t122222 = true := by
  decide +kernel
def t122221 : CertTree := (.advance 3 5 t158940)
theorem t122221_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,7,2,10,6] [] [] t122221 = true := by
  dsimp only [t122221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158940_ok]
  decide +kernel
def t122220 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t122220_ok : checkTreeNode 11 72 11 [1,4,0,3,8,10,7,2,0,6] [] [] t122220 = true := by
  decide +kernel
def t122219 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t122219_ok : checkTreeNode 11 72 11 [1,4,10,3,8,0,7,2,0,6] [] [] t122219 = true := by
  decide +kernel
def t122218 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122218_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,7,2,0,6] [10] [] t122218 = true := by
  decide +kernel
def t122217 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t122217_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,9,2,6,7] [] [] t122217 = true := by
  decide +kernel
def t122216 : CertTree := (.conflictDup 3 5 8 10)
theorem t122216_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,9,2,6,7] [] [] t122216 = true := by
  decide +kernel
def t122215 : CertTree := (.conflictDup 2 4 8 10)
theorem t122215_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,9,2,6,7] [] [] t122215 = true := by
  decide +kernel
def t122214 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122214_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,9,2,6,7] [10] [] t122214 = true := by
  decide +kernel
def t122213 : CertTree := (.branch false t158937 [(2,t158938),(4,t158939)])
theorem t122213_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,10,2,6,7] [] [] t122213 = true := by
  dsimp only [t122213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158937_ok,t158938_ok,t158939_ok]
  decide +kernel
def t122212 : CertTree := (.conflictDup 3 5 8 10)
theorem t122212_ok : checkTreeNode 11 72 11 [1,4,0,3,10,9,0,2,6,7] [] [] t122212 = true := by
  decide +kernel
def t122211 : CertTree := (.conflictDup 2 4 8 10)
theorem t122211_ok : checkTreeNode 11 72 11 [1,4,10,3,0,9,0,2,6,7] [] [] t122211 = true := by
  decide +kernel
def t122210 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122210_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,0,2,6,7] [10] [] t122210 = true := by
  decide +kernel
def t122209 : CertTree := (.conflictDup 3 5 6 8)
theorem t122209_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,10,2,6,7] [] [] t122209 = true := by
  decide +kernel
def t122208 : CertTree := (.branch false t158934 [(2,t158935),(6,t158936)])
theorem t122208_ok : checkTreeNode 11 72 11 [1,4,0,3,9,10,0,2,6,7] [] [] t122208 = true := by
  dsimp only [t122208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158934_ok,t158935_ok,t158936_ok]
  decide +kernel
def t122207 : CertTree := (.conflictDup 2 4 8 10)
theorem t122207_ok : checkTreeNode 11 72 11 [1,4,10,3,9,0,0,2,6,7] [] [] t122207 = true := by
  decide +kernel
def t122206 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122206_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,0,2,6,7] [10] [] t122206 = true := by
  decide +kernel
def t122205 : CertTree := (.conflictDup 5 7 7 10)
theorem t122205_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,10,2,6,9] [] [] t122205 = true := by
  decide +kernel
def t122204 : CertTree := (.conflictDup 4 6 7 10)
theorem t122204_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,0,2,6,9] [] [] t122204 = true := by
  decide +kernel
def t122203 : CertTree := (.conflictDup 0 3 8 10)
theorem t122203_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,0,2,6,9] [] [] t122203 = true := by
  decide +kernel
def t122202 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122202_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,2,6,9] [10] [] t122202 = true := by
  decide +kernel
def t122201 : CertTree := (.branch false t158930 [(2,t158931),(5,t158932),(6,t158933)])
theorem t122201_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,0,2,6,9] [] [] t122201 = true := by
  dsimp only [t122201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158930_ok,t158931_ok,t158932_ok,t158933_ok]
  decide +kernel
def t122200 : CertTree := (.conflictDup 5 7 8 10)
theorem t122200_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,6,2,9,7] [] [] t122200 = true := by
  decide +kernel
def t122199 : CertTree := (.advance 7 9 t158929)
theorem t122199_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,6,2,9,7] [] [] t122199 = true := by
  dsimp only [t122199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158929_ok]
  decide +kernel
def t122198 : CertTree := (.conflictDup 0 4 7 10)
theorem t122198_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,6,2,9,7] [] [] t122198 = true := by
  decide +kernel
def t122197 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122197_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,6,2,9,7] [10] [] t122197 = true := by
  decide +kernel
def t122196 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t122196_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,10,2,7,8] [] [] t122196 = true := by
  decide +kernel
def t122195 : CertTree := (.branch false t158926 [(2,t158927),(6,t158928)])
theorem t122195_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,0,2,7,8] [] [] t122195 = true := by
  dsimp only [t122195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158926_ok,t158927_ok,t158928_ok]
  decide +kernel
def t122194 : CertTree := (.conflictDup 0 3 8 10)
theorem t122194_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,0,2,7,8] [] [] t122194 = true := by
  decide +kernel
def t122193 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122193_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,0,2,7,8] [10] [] t122193 = true := by
  decide +kernel
def t122192 : CertTree := (.branch false t158922 [(2,t158923),(5,t158924),(6,t158925)])
theorem t122192_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,0,2,8,7] [] [] t122192 = true := by
  dsimp only [t122192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158922_ok,t158923_ok,t158924_ok,t158925_ok]
  decide +kernel
def t83554 : CertTree := (.advance 6 8 t122235)
theorem t83554_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,8,2,7,6] [] [] t83554 = true := by
  dsimp only [t83554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122235_ok]
  decide +kernel
def t83553 : CertTree := (.branch false t122231 [(2,t122232),(4,t122233),(6,t122234)])
theorem t83553_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,0,2,7,6] [] [] t83553 = true := by
  dsimp only [t83553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122231_ok,t122232_ok,t122233_ok,t122234_ok]
  decide +kernel
def t83552 : CertTree := (.branch false t122227 [(2,t122228),(5,t122229),(6,t122230)])
theorem t83552_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,0,2,7,6] [] [] t83552 = true := by
  dsimp only [t83552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122227_ok,t122228_ok,t122229_ok,t122230_ok]
  decide +kernel
def t83551 : CertTree := (.advance 7 9 t122226)
theorem t83551_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,2,8,6] [] [] t83551 = true := by
  dsimp only [t83551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122226_ok]
  decide +kernel
def t83550 : CertTree := (.branch false t122222 [(2,t122223),(4,t122224),(8,t122225)])
theorem t83550_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,7,2,0,6] [] [] t83550 = true := by
  dsimp only [t83550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122222_ok,t122223_ok,t122224_ok,t122225_ok]
  decide +kernel
def t83549 : CertTree := (.branch false t122218 [(2,t122219),(5,t122220),(8,t122221)])
theorem t83549_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,7,2,0,6] [] [] t83549 = true := by
  dsimp only [t83549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122218_ok,t122219_ok,t122220_ok,t122221_ok]
  decide +kernel
def t83548 : CertTree := (.conflictDup 5 7 7 10)
theorem t83548_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,2,8,6] [] [] t83548 = true := by
  decide +kernel
def t83547 : CertTree := (.conflictDup 4 6 7 10)
theorem t83547_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,2,8,6] [] [] t83547 = true := by
  decide +kernel
def t83546 : CertTree := (.conflictDup 0 3 8 10)
theorem t83546_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,2,8,6] [] [] t83546 = true := by
  decide +kernel
def t83545 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83545_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,2,8,6] [9] [] t83545 = true := by
  decide +kernel
def t83544 : CertTree := (.conflictDup 5 7 8 10)
theorem t83544_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,8,2,9,6] [] [] t83544 = true := by
  decide +kernel
def t83543 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83543_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,8,2,0,6] [] [] t83543 = true := by
  decide +kernel
def t83542 : CertTree := (.conflictDup 0 4 5 8)
theorem t83542_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,8,2,0,6] [] [] t83542 = true := by
  decide +kernel
def t83541 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83541_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,8,2,0,6] [9] [] t83541 = true := by
  decide +kernel
def t83540 : CertTree := (.conflictDup 4 6 8 10)
theorem t83540_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,0,2,9,6] [] [] t83540 = true := by
  decide +kernel
def t83539 : CertTree := (.conflictDup 3 5 6 8)
theorem t83539_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,9,2,0,6] [] [] t83539 = true := by
  decide +kernel
def t83538 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t83538_ok : checkTreeNode 11 72 10 [1,4,9,3,8,7,0,2,0,6] [] [] t83538 = true := by
  decide +kernel
def t83537 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83537_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,0,2,0,6] [9] [] t83537 = true := by
  decide +kernel
def t83536 : CertTree := (.conflictDup 4 6 8 10)
theorem t83536_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,0,2,9,6] [] [] t83536 = true := by
  decide +kernel
def t83535 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83535_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,9,2,0,6] [] [] t83535 = true := by
  decide +kernel
def t83534 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t83534_ok : checkTreeNode 11 72 10 [1,4,9,3,7,8,0,2,0,6] [] [] t83534 = true := by
  decide +kernel
def t83533 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83533_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,0,2,0,6] [9] [] t83533 = true := by
  decide +kernel
def t83532 : CertTree := (.branch false t122214 [(2,t122215),(4,t122216),(5,t122217)])
theorem t83532_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,9,2,6,7] [] [] t83532 = true := by
  dsimp only [t83532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122214_ok,t122215_ok,t122216_ok,t122217_ok]
  decide +kernel
def t83531 : CertTree := (.branch false t122210 [(2,t122211),(4,t122212),(6,t122213)])
theorem t83531_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,0,2,6,7] [] [] t83531 = true := by
  dsimp only [t83531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122210_ok,t122211_ok,t122212_ok,t122213_ok]
  decide +kernel
def t83530 : CertTree := (.branch false t122206 [(2,t122207),(5,t122208),(6,t122209)])
theorem t83530_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,0,2,6,7] [] [] t83530 = true := by
  dsimp only [t83530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122206_ok,t122207_ok,t122208_ok,t122209_ok]
  decide +kernel
def t83529 : CertTree := (.conflictDup 1 3 8 10)
theorem t83529_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,0,2,6,7] [] [] t83529 = true := by
  decide +kernel
def t83528 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83528_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,0,2,6,7] [9] [] t83528 = true := by
  decide +kernel
def t83527 : CertTree := (.branch false t122202 [(2,t122203),(4,t122204),(6,t122205)])
theorem t83527_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,2,6,9] [] [] t83527 = true := by
  dsimp only [t83527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122202_ok,t122203_ok,t122204_ok,t122205_ok]
  decide +kernel
def t83526 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83526_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,2,6,0] [] [] t83526 = true := by
  decide +kernel
def t83525 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t83525_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,2,6,0] [] [] t83525 = true := by
  decide +kernel
def t83524 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83524_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,2,6,0] [] [] t83524 = true := by
  decide +kernel
def t83523 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83523_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,2,6,0] [9] [] t83523 = true := by
  decide +kernel
def t83522 : CertTree := (.advance 3 5 t122201)
theorem t83522_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,2,6,9] [] [] t83522 = true := by
  dsimp only [t83522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122201_ok]
  decide +kernel
def t83521 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t83521_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,9,2,6,0] [] [] t83521 = true := by
  decide +kernel
def t83520 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83520_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,0,2,6,0] [] [] t83520 = true := by
  decide +kernel
def t83519 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83519_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,0,2,6,0] [] [] t83519 = true := by
  decide +kernel
def t83518 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83518_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,2,6,0] [9] [] t83518 = true := by
  decide +kernel
def t83517 : CertTree := (.branch false t122197 [(2,t122198),(4,t122199),(5,t122200)])
theorem t83517_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,6,2,9,7] [] [] t83517 = true := by
  dsimp only [t83517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122197_ok,t122198_ok,t122199_ok,t122200_ok]
  decide +kernel
def t83516 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t83516_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,6,2,0,7] [] [] t83516 = true := by
  decide +kernel
def t83515 : CertTree := (.dual 16 [(1,p 0x54a4a0524e4c831441882c518828c2),(1,p 0x54a4a0524e44731431882c418820c2)] [])
theorem t83515_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,6,2,0,7] [] [] t83515 = true := by
  decide +kernel
def t83514 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t83514_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,6,2,0,7] [] [] t83514 = true := by
  decide +kernel
def t83513 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83513_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,6,2,0,7] [9] [] t83513 = true := by
  decide +kernel
def t83512 : CertTree := (.conflictDup 5 7 8 10)
theorem t83512_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,9,2,8,7] [] [] t83512 = true := by
  decide +kernel
def t83511 : CertTree := (.conflictDup 4 6 8 10)
theorem t83511_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,0,2,8,7] [] [] t83511 = true := by
  decide +kernel
def t83510 : CertTree := (.conflictDup 0 4 7 10)
theorem t83510_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,0,2,8,7] [] [] t83510 = true := by
  decide +kernel
def t83509 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83509_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,2,8,7] [9] [] t83509 = true := by
  decide +kernel
def t83508 : CertTree := (.conflictDup 3 5 7 9)
theorem t83508_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,2,9,7] [] [] t83508 = true := by
  decide +kernel
def t83507 : CertTree := (.conflictDup 3 5 6 8)
theorem t83507_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,9,2,0,7] [] [] t83507 = true := by
  decide +kernel
def t83506 : CertTree := (.conflictDup 0 3 4 6)
theorem t83506_ok : checkTreeNode 11 72 10 [1,4,9,3,8,6,0,2,0,7] [] [] t83506 = true := by
  decide +kernel
def t83505 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83505_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,2,0,7] [9] [] t83505 = true := by
  decide +kernel
def t83504 : CertTree := (.branch false t122193 [(2,t122194),(4,t122195),(6,t122196)])
theorem t83504_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,2,7,8] [] [] t83504 = true := by
  dsimp only [t83504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122193_ok,t122194_ok,t122195_ok,t122196_ok]
  decide +kernel
def t83503 : CertTree := (.advance 7 9 t122192)
theorem t83503_ok : checkTreeNode 11 72 10 [1,4,0,3,6,0,0,2,8,7] [] [] t83503 = true := by
  dsimp only [t83503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122192_ok]
  decide +kernel
def t49460 : CertTree := (.advance 7 9 t83554)
theorem t49460_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,8,2,7,6] [] [] t49460 = true := by
  dsimp only [t49460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83554_ok]
  decide +kernel
def t49459 : CertTree := (.advance 7 9 t83553)
theorem t49459_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,0,2,7,6] [] [] t49459 = true := by
  dsimp only [t49459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83553_ok]
  decide +kernel
def t49458 : CertTree := (.advance 7 9 t83552)
theorem t49458_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,0,2,7,6] [] [] t49458 = true := by
  dsimp only [t49458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83552_ok]
  decide +kernel
def t49457 : CertTree := (.conflictDup 0 3 8 10)
theorem t49457_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,0,2,7,6] [] [] t49457 = true := by
  decide +kernel
def t49456 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t49456_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,0,2,7,6] [8] [] t49456 = true := by
  decide +kernel
def t49455 : CertTree := (.advance 6 8 t83551)
theorem t49455_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,2,8,6] [] [] t49455 = true := by
  dsimp only [t49455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83551_ok]
  decide +kernel
def t49454 : CertTree := (.advance 6 8 t83550)
theorem t49454_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,7,2,0,6] [] [] t49454 = true := by
  dsimp only [t49454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83550_ok]
  decide +kernel
def t49453 : CertTree := (.advance 6 8 t83549)
theorem t49453_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,7,2,0,6] [] [] t49453 = true := by
  dsimp only [t49453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83549_ok]
  decide +kernel
def t49452 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t49452_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,7,2,0,6] [] [] t49452 = true := by
  decide +kernel
def t49451 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t49451_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,2,0,6] [8] [] t49451 = true := by
  decide +kernel
def t49450 : CertTree := (.branch false t83545 [(2,t83546),(4,t83547),(6,t83548)])
theorem t49450_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,2,8,6] [] [] t49450 = true := by
  dsimp only [t49450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83545_ok,t83546_ok,t83547_ok,t83548_ok]
  decide +kernel
def t49449 : CertTree := (.branch false t83541 [(2,t83542),(4,t83543),(8,t83544)])
theorem t49449_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,8,2,0,6] [] [] t49449 = true := by
  dsimp only [t49449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83541_ok,t83542_ok,t83543_ok,t83544_ok]
  decide +kernel
def t49448 : CertTree := (.branch false t83537 [(2,t83538),(6,t83539),(8,t83540)])
theorem t49448_ok : checkTreeNode 11 72 9 [1,4,0,3,8,7,0,2,0,6] [] [] t49448 = true := by
  dsimp only [t49448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83537_ok,t83538_ok,t83539_ok,t83540_ok]
  decide +kernel
def t49447 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49447_ok : checkTreeNode 11 72 9 [1,4,8,3,0,7,0,2,0,6] [] [] t49447 = true := by
  decide +kernel
def t49446 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49446_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,2,0,6] [8] [] t49446 = true := by
  decide +kernel
def t49445 : CertTree := (.conflictDup 3 5 7 9)
theorem t49445_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,2,8,6] [] [] t49445 = true := by
  decide +kernel
def t49444 : CertTree := (.conflictDup 3 5 6 8)
theorem t49444_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,8,2,0,6] [] [] t49444 = true := by
  decide +kernel
def t49443 : CertTree := (.branch false t83533 [(2,t83534),(6,t83535),(8,t83536)])
theorem t49443_ok : checkTreeNode 11 72 9 [1,4,0,3,7,8,0,2,0,6] [] [] t49443 = true := by
  dsimp only [t49443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83533_ok,t83534_ok,t83535_ok,t83536_ok]
  decide +kernel
def t49442 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49442_ok : checkTreeNode 11 72 9 [1,4,8,3,7,0,0,2,0,6] [] [] t49442 = true := by
  decide +kernel
def t49441 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49441_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,2,0,6] [8] [] t49441 = true := by
  decide +kernel
def t49440 : CertTree := (.branch false t83528 [(2,t83529),(4,t83530),(5,t83531),(6,t83532)])
theorem t49440_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,0,2,6,7] [] [] t49440 = true := by
  dsimp only [t49440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83528_ok,t83529_ok,t83530_ok,t83531_ok,t83532_ok]
  decide +kernel
def t49439 : CertTree := (.branch false t83523 [(2,t83524),(4,t83525),(6,t83526),(9,t83527)])
theorem t49439_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,2,6,0] [] [] t49439 = true := by
  dsimp only [t49439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83523_ok,t83524_ok,t83525_ok,t83526_ok,t83527_ok]
  decide +kernel
def t49438 : CertTree := (.branch false t83518 [(2,t83519),(5,t83520),(6,t83521),(9,t83522)])
theorem t49438_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,2,6,0] [] [] t49438 = true := by
  dsimp only [t49438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83518_ok,t83519_ok,t83520_ok,t83521_ok,t83522_ok]
  decide +kernel
def t49437 : CertTree := (.branch false t83513 [(2,t83514),(4,t83515),(5,t83516),(8,t83517)])
theorem t49437_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,2,0,7] [] [] t49437 = true := by
  dsimp only [t49437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83513_ok,t83514_ok,t83515_ok,t83516_ok,t83517_ok]
  decide +kernel
def t49436 : CertTree := (.branch false t83509 [(2,t83510),(4,t83511),(6,t83512)])
theorem t49436_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,2,8,7] [] [] t49436 = true := by
  dsimp only [t49436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83509_ok,t83510_ok,t83511_ok,t83512_ok]
  decide +kernel
def t49435 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622314824418820c2),(526,p 0x2a525025271e314824418820c2)] [])
theorem t49435_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,8,2,0,7] [] [] t49435 = true := by
  decide +kernel
def t49434 : CertTree := (.branch false t83505 [(2,t83506),(6,t83507),(8,t83508)])
theorem t49434_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,0,2,0,7] [] [] t49434 = true := by
  dsimp only [t49434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83505_ok,t83506_ok,t83507_ok,t83508_ok]
  decide +kernel
def t49433 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49433_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,0,2,0,7] [] [] t49433 = true := by
  decide +kernel
def t49432 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49432_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,2,0,7] [8] [] t49432 = true := by
  decide +kernel
def t49431 : CertTree := (.advance 7 9 t83504)
theorem t49431_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,2,7,8] [] [] t49431 = true := by
  dsimp only [t49431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83504_ok]
  decide +kernel
def t49430 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t49430_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,8,2,7,0] [] [] t49430 = true := by
  decide +kernel
def t49429 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t49429_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,0,2,7,0] [] [] t49429 = true := by
  decide +kernel
def t49428 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49428_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,0,2,7,0] [] [] t49428 = true := by
  decide +kernel
def t49427 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49427_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,2,7,0] [8] [] t49427 = true := by
  decide +kernel
def t49426 : CertTree := (.advance 3 5 t83503)
theorem t49426_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,0,2,8,7] [] [] t49426 = true := by
  dsimp only [t49426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83503_ok]
  decide +kernel
def t49425 : CertTree := (.dual 10000 [(556,p 0x54a4a0524e4c831441882c518828c2),(555,p 0x54a4a0524e44831439882c518828c2),(2778,p 0x4a52)] [])
theorem t49425_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,8,2,0,7] [] [] t49425 = true := by
  decide +kernel
def t49424 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2),(3636,p 0x4a52)] [])
theorem t49424_ok : checkTreeNode 11 72 9 [1,4,0,3,6,8,0,2,0,7] [] [] t49424 = true := by
  decide +kernel
def t49423 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49423_ok : checkTreeNode 11 72 9 [1,4,8,3,6,0,0,2,0,7] [] [] t49423 = true := by
  decide +kernel
def t49422 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49422_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,0,2,0,7] [8] [] t49422 = true := by
  decide +kernel
def t25130 : CertTree := (.branch false t49456 [(2,t49457),(4,t49458),(5,t49459),(6,t49460)])
theorem t25130_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,2,7,6] [] [] t25130 = true := by
  dsimp only [t25130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49456_ok,t49457_ok,t49458_ok,t49459_ok,t49460_ok]
  decide +kernel
def t25129 : CertTree := (.branch false t49451 [(2,t49452),(4,t49453),(5,t49454),(8,t49455)])
theorem t25129_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,7,2,0,6] [] [] t25129 = true := by
  dsimp only [t25129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49451_ok,t49452_ok,t49453_ok,t49454_ok,t49455_ok]
  decide +kernel
def t25128 : CertTree := (.branch false t49446 [(2,t49447),(4,t49448),(6,t49449),(8,t49450)])
theorem t25128_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,0,2,0,6] [] [] t25128 = true := by
  dsimp only [t25128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49446_ok,t49447_ok,t49448_ok,t49449_ok,t49450_ok]
  decide +kernel
def t25127 : CertTree := (.branch false t49441 [(2,t49442),(5,t49443),(6,t49444),(8,t49445)])
theorem t25127_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,0,2,0,6] [] [] t25127 = true := by
  dsimp only [t25127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49441_ok,t49442_ok,t49443_ok,t49444_ok,t49445_ok]
  decide +kernel
def t25126 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t25126_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,0,2,0,6] [] [] t25126 = true := by
  decide +kernel
def t25125 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t25125_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,2,0,6] [7] [] t25125 = true := by
  decide +kernel
def t25124 : CertTree := (.advance 7 9 t49440)
theorem t25124_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,2,6,7] [] [] t25124 = true := by
  dsimp only [t25124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49440_ok]
  decide +kernel
def t25123 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t25123_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,7,2,6,0] [] [] t25123 = true := by
  decide +kernel
def t25122 : CertTree := (.advance 7 9 t49439)
theorem t25122_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,0,2,6,0] [] [] t25122 = true := by
  dsimp only [t25122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49439_ok]
  decide +kernel
def t25121 : CertTree := (.advance 7 9 t49438)
theorem t25121_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,0,2,6,0] [] [] t25121 = true := by
  dsimp only [t25121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49438_ok]
  decide +kernel
def t25120 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t25120_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,0,2,6,0] [] [] t25120 = true := by
  decide +kernel
def t25119 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t25119_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,2,6,0] [7] [] t25119 = true := by
  decide +kernel
def t25118 : CertTree := (.advance 6 8 t49437)
theorem t25118_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,2,0,7] [] [] t25118 = true := by
  dsimp only [t25118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49437_ok]
  decide +kernel
def t25117 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t25117_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,2,7,0] [] [] t25117 = true := by
  decide +kernel
def t25116 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t25116_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,6,2,0,0] [] [] t25116 = true := by
  decide +kernel
def t25115 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(1,p 0xaa64a50)] [])
theorem t25115_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,6,2,0,0] [] [] t25115 = true := by
  decide +kernel
def t25114 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e5511ca40c51852882942),(2,p 0x55529281493913c62902946),(2,p 0x1554a4a079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t25114_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,6,2,0,0] [] [] t25114 = true := by
  decide +kernel
def t25113 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t25113_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,2,0,0] [7] [] t25113 = true := by
  decide +kernel
def t25112 : CertTree := (.branch false t49432 [(2,t49433),(4,t49434),(6,t49435),(8,t49436)])
theorem t25112_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,2,0,7] [] [] t25112 = true := by
  dsimp only [t25112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49432_ok,t49433_ok,t49434_ok,t49435_ok,t49436_ok]
  decide +kernel
def t25111 : CertTree := (.branch false t49427 [(2,t49428),(4,t49429),(6,t49430),(9,t49431)])
theorem t25111_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,2,7,0] [] [] t25111 = true := by
  dsimp only [t25111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49427_ok,t49428_ok,t49429_ok,t49430_ok,t49431_ok]
  decide +kernel
def t25110 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t25110_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,7,2,0,0] [] [] t25110 = true := by
  decide +kernel
def t25109 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25109_ok : checkTreeNode 11 72 8 [1,4,0,3,7,6,0,2,0,0] [] [] t25109 = true := by
  decide +kernel
def t25108 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t25108_ok : checkTreeNode 11 72 8 [1,4,7,3,0,6,0,2,0,0] [] [] t25108 = true := by
  decide +kernel
def t25107 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t25107_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,2,0,0] [7] [] t25107 = true := by
  decide +kernel
def t25106 : CertTree := (.branch false t49422 [(2,t49423),(5,t49424),(6,t49425),(8,t49426)])
theorem t25106_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,2,0,7] [] [] t25106 = true := by
  dsimp only [t25106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49422_ok,t49423_ok,t49424_ok,t49425_ok,t49426_ok]
  decide +kernel
def t25105 : CertTree := (.conflictDup 3 5 7 9)
theorem t25105_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,2,7,0] [] [] t25105 = true := by
  decide +kernel
def t25104 : CertTree := (.conflictDup 3 5 6 8)
theorem t25104_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,7,2,0,0] [] [] t25104 = true := by
  decide +kernel
def t25103 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25103_ok : checkTreeNode 11 72 8 [1,4,0,3,6,7,0,2,0,0] [] [] t25103 = true := by
  decide +kernel
def t25102 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t25102_ok : checkTreeNode 11 72 8 [1,4,7,3,6,0,0,2,0,0] [] [] t25102 = true := by
  decide +kernel
def t25101 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t25101_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,2,0,0] [7] [] t25101 = true := by
  decide +kernel
def t10124 : CertTree := (.branch false t25125 [(2,t25126),(4,t25127),(5,t25128),(6,t25129),(8,t25130)])
theorem t10124_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,2,0,6] [] [] t10124 = true := by
  dsimp only [t10124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25125_ok,t25126_ok,t25127_ok,t25128_ok,t25129_ok,t25130_ok]
  decide +kernel
def t10123 : CertTree := (.branch false t25119 [(2,t25120),(4,t25121),(5,t25122),(6,t25123),(9,t25124)])
theorem t10123_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,2,6,0] [] [] t10123 = true := by
  dsimp only [t10123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25119_ok,t25120_ok,t25121_ok,t25122_ok,t25123_ok,t25124_ok]
  decide +kernel
def t10122 : CertTree := (.branch false t25113 [(2,t25114),(4,t25115),(5,t25116),(8,t25117),(9,t25118)])
theorem t10122_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,6,2,0,0] [] [] t10122 = true := by
  dsimp only [t10122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25113_ok,t25114_ok,t25115_ok,t25116_ok,t25117_ok,t25118_ok]
  decide +kernel
def t10121 : CertTree := (.branch false t25107 [(2,t25108),(4,t25109),(6,t25110),(8,t25111),(9,t25112)])
theorem t10121_ok : checkTreeNode 11 72 7 [1,4,0,3,0,6,0,2,0,0] [] [] t10121 = true := by
  dsimp only [t10121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25107_ok,t25108_ok,t25109_ok,t25110_ok,t25111_ok,t25112_ok]
  decide +kernel
def t10120 : CertTree := (.branch false t25101 [(2,t25102),(5,t25103),(6,t25104),(8,t25105),(9,t25106)])
theorem t10120_ok : checkTreeNode 11 72 7 [1,4,0,3,6,0,0,2,0,0] [] [] t10120 = true := by
  dsimp only [t10120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25101_ok,t25102_ok,t25103_ok,t25104_ok,t25105_ok,t25106_ok]
  decide +kernel
def t10119 : CertTree := (.dual 10001 [(833,p 0xaaa52505533462903146),(834,p 0xaaa52504d13462902946)] [])
theorem t10119_ok : checkTreeNode 11 72 7 [1,4,6,3,0,0,0,2,0,0] [] [] t10119 = true := by
  decide +kernel
def t10118 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t10118_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,2,0,0] [6] [] t10118 = true := by
  decide +kernel
def t3140 : CertTree := (.branch false t10118 [(2,t10119),(4,t10120),(5,t10121),(6,t10122),(8,t10123),(9,t10124)])
theorem t3140_ok : checkTreeNode 11 72 6 [1,4,0,3,0,0,0,2,0,0] [] [] t3140 = true := by
  dsimp only [t3140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10118_ok,t10119_ok,t10120_ok,t10121_ok,t10122_ok,t10123_ok,t10124_ok]
  decide +kernel
def t687 : CertTree := (.dual 10002 [(833,p 0x55529282a89e314818a3122082),(834,p 0x55529282689a314814a3122082),(416,p 0xaa64a50)] [])
theorem t687_ok : checkTreeNode 11 72 5 [1,0,4,3,0,0,0,2,0,0] [] [] t687 = true := by
  decide +kernel
def t686 : CertTree := (.advance 0 2 t3140)
theorem t686_ok : checkTreeNode 11 72 5 [1,4,0,3,0,0,0,2,0,0] [] [] t686 = true := by
  dsimp only [t686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3140_ok]
  decide +kernel
end Pure11L72
