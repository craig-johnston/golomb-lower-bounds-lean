import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221163 : CertTree := (.conflictDup 5 7 7 9)
theorem t221163_ok : checkTreeNode 11 72 15 [1,6,0,3,8,2,14,12,4,5] [] [] t221163 = true := by
  decide +kernel
def t221162 : CertTree := (.conflictDup 0 3 7 10)
theorem t221162_ok : checkTreeNode 11 72 15 [1,6,14,3,8,2,0,12,4,5] [] [] t221162 = true := by
  decide +kernel
def t221161 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t221161_ok : checkTreeNode 11 72 15 [1,6,0,3,8,2,0,12,4,5] [14] [] t221161 = true := by
  decide +kernel
def t209559 : CertTree := (.conflictDup 0 4 7 10)
theorem t209559_ok : checkTreeNode 11 72 14 [1,11,7,3,0,2,6,13,4,5] [] [] t209559 = true := by
  decide +kernel
def t209558 : CertTree := (.conflictDup 1 4 4 7)
theorem t209558_ok : checkTreeNode 11 72 14 [1,11,7,3,13,2,6,0,4,5] [] [] t209558 = true := by
  decide +kernel
def t209557 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209557_ok : checkTreeNode 11 72 14 [1,11,7,3,0,2,6,0,4,5] [13] [] t209557 = true := by
  decide +kernel
def t209556 : CertTree := (.branch false t221161 [(2,t221162),(6,t221163)])
theorem t209556_ok : checkTreeNode 11 72 14 [1,6,0,3,8,2,0,12,4,5] [] [] t209556 = true := by
  dsimp only [t209556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221161_ok,t221162_ok,t221163_ok]
  decide +kernel
def t209555 : CertTree := (.conflictDup 1 4 7 9)
theorem t209555_ok : checkTreeNode 11 72 14 [1,6,8,3,0,2,10,13,4,5] [] [] t209555 = true := by
  decide +kernel
def t209554 : CertTree := (.conflictDup 0 3 4 6)
theorem t209554_ok : checkTreeNode 11 72 14 [1,6,8,3,13,2,10,0,4,5] [] [] t209554 = true := by
  decide +kernel
def t209553 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209553_ok : checkTreeNode 11 72 14 [1,6,8,3,0,2,10,0,4,5] [13] [] t209553 = true := by
  decide +kernel
def t209552 : CertTree := (.conflictDup 1 4 7 9)
theorem t209552_ok : checkTreeNode 11 72 14 [1,5,9,3,0,2,8,13,4,7] [] [] t209552 = true := by
  decide +kernel
def t209551 : CertTree := (.conflictDup 0 3 4 6)
theorem t209551_ok : checkTreeNode 11 72 14 [1,5,9,3,13,2,8,0,4,7] [] [] t209551 = true := by
  decide +kernel
def t209550 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209550_ok : checkTreeNode 11 72 14 [1,5,9,3,0,2,8,0,4,7] [13] [] t209550 = true := by
  decide +kernel
def t187197 : CertTree := (.conflictDup 3 5 7 10)
theorem t187197_ok : checkTreeNode 11 72 13 [1,7,0,3,12,2,11,6,4,5] [] [] t187197 = true := by
  decide +kernel
def t187196 : CertTree := (.conflictDup 2 4 7 10)
theorem t187196_ok : checkTreeNode 11 72 13 [1,7,12,3,0,2,11,6,4,5] [] [] t187196 = true := by
  decide +kernel
def t187195 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187195_ok : checkTreeNode 11 72 13 [1,7,0,3,0,2,11,6,4,5] [12] [] t187195 = true := by
  decide +kernel
def t187194 : CertTree := (.conflictDup 3 5 5 7)
theorem t187194_ok : checkTreeNode 11 72 13 [1,7,0,3,11,2,12,6,4,5] [] [] t187194 = true := by
  decide +kernel
def t187193 : CertTree := (.conflictDup 2 4 7 10)
theorem t187193_ok : checkTreeNode 11 72 13 [1,7,12,3,11,2,0,6,4,5] [] [] t187193 = true := by
  decide +kernel
def t187192 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187192_ok : checkTreeNode 11 72 13 [1,7,0,3,11,2,0,6,4,5] [12] [] t187192 = true := by
  decide +kernel
def t187191 : CertTree := (.conflictDup 0 4 6 9)
theorem t187191_ok : checkTreeNode 11 72 13 [1,7,11,3,0,2,12,6,4,5] [] [] t187191 = true := by
  decide +kernel
def t187190 : CertTree := (.conflictDup 3 5 7 10)
theorem t187190_ok : checkTreeNode 11 72 13 [1,7,11,3,12,2,0,6,4,5] [] [] t187190 = true := by
  decide +kernel
def t187189 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t187189_ok : checkTreeNode 11 72 13 [1,7,11,3,0,2,0,6,4,5] [12] [] t187189 = true := by
  decide +kernel
def t187188 : CertTree := (.branch false t209557 [(4,t209558),(7,t209559)])
theorem t187188_ok : checkTreeNode 11 72 13 [1,11,7,3,0,2,6,0,4,5] [] [] t187188 = true := by
  dsimp only [t187188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209557_ok,t209558_ok,t209559_ok]
  decide +kernel
def t187187 : CertTree := (.conflictDup 3 5 7 9)
theorem t187187_ok : checkTreeNode 11 72 13 [1,6,0,3,12,2,8,11,4,5] [] [] t187187 = true := by
  decide +kernel
def t187186 : CertTree := (.conflictDup 2 4 7 9)
theorem t187186_ok : checkTreeNode 11 72 13 [1,6,12,3,0,2,8,11,4,5] [] [] t187186 = true := by
  decide +kernel
def t187185 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187185_ok : checkTreeNode 11 72 13 [1,6,0,3,0,2,8,11,4,5] [12] [] t187185 = true := by
  decide +kernel
def t187184 : CertTree := (.conflictDup 4 7 7 10)
theorem t187184_ok : checkTreeNode 11 72 13 [1,6,0,3,11,2,8,12,4,5] [] [] t187184 = true := by
  decide +kernel
def t187183 : CertTree := (.conflictDup 1 4 4 7)
theorem t187183_ok : checkTreeNode 11 72 13 [1,6,12,3,11,2,8,0,4,5] [] [] t187183 = true := by
  decide +kernel
def t187182 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187182_ok : checkTreeNode 11 72 13 [1,6,0,3,11,2,8,0,4,5] [12] [] t187182 = true := by
  decide +kernel
def t187181 : CertTree := (.conflictDup 0 4 7 10)
theorem t187181_ok : checkTreeNode 11 72 13 [1,6,11,3,0,2,8,12,4,5] [] [] t187181 = true := by
  decide +kernel
def t187180 : CertTree := (.conflictDup 2 4 4 6)
theorem t187180_ok : checkTreeNode 11 72 13 [1,6,11,3,12,2,8,0,4,5] [] [] t187180 = true := by
  decide +kernel
def t187179 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187179_ok : checkTreeNode 11 72 13 [1,6,11,3,0,2,8,0,4,5] [12] [] t187179 = true := by
  decide +kernel
def t187178 : CertTree := (.advance 3 6 t209556)
theorem t187178_ok : checkTreeNode 11 72 13 [1,6,0,3,8,2,0,12,4,5] [] [] t187178 = true := by
  dsimp only [t187178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209556_ok]
  decide +kernel
def t187177 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187177_ok : checkTreeNode 11 72 13 [1,6,0,3,8,2,12,0,4,5] [] [] t187177 = true := by
  decide +kernel
def t187176 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t187176_ok : checkTreeNode 11 72 13 [1,6,12,3,8,2,0,0,4,5] [] [] t187176 = true := by
  decide +kernel
def t187175 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t187175_ok : checkTreeNode 11 72 13 [1,6,0,3,8,2,0,0,4,5] [12] [] t187175 = true := by
  decide +kernel
def t187174 : CertTree := (.branch false t209553 [(4,t209554),(7,t209555)])
theorem t187174_ok : checkTreeNode 11 72 13 [1,6,8,3,0,2,10,0,4,5] [] [] t187174 = true := by
  dsimp only [t187174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209553_ok,t209554_ok,t209555_ok]
  decide +kernel
def t187173 : CertTree := (.conflictDup 3 5 5 7)
theorem t187173_ok : checkTreeNode 11 72 13 [1,7,0,3,11,2,12,5,4,6] [] [] t187173 = true := by
  decide +kernel
def t187172 : CertTree := (.conflictDup 2 4 7 10)
theorem t187172_ok : checkTreeNode 11 72 13 [1,7,12,3,11,2,0,5,4,6] [] [] t187172 = true := by
  decide +kernel
def t187171 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187171_ok : checkTreeNode 11 72 13 [1,7,0,3,11,2,0,5,4,6] [12] [] t187171 = true := by
  decide +kernel
def t187170 : CertTree := (.conflictDup 1 4 6 9)
theorem t187170_ok : checkTreeNode 11 72 13 [1,7,11,3,0,2,12,5,4,6] [] [] t187170 = true := by
  decide +kernel
def t187169 : CertTree := (.conflictDup 3 5 7 10)
theorem t187169_ok : checkTreeNode 11 72 13 [1,7,11,3,12,2,0,5,4,6] [] [] t187169 = true := by
  decide +kernel
def t187168 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t187168_ok : checkTreeNode 11 72 13 [1,7,11,3,0,2,0,5,4,6] [12] [] t187168 = true := by
  decide +kernel
def t187167 : CertTree := (.conflictDup 3 6 7 9)
theorem t187167_ok : checkTreeNode 11 72 13 [1,8,0,3,11,2,5,12,4,6] [] [] t187167 = true := by
  decide +kernel
def t187166 : CertTree := (.conflictDup 0 3 3 7)
theorem t187166_ok : checkTreeNode 11 72 13 [1,8,12,3,11,2,5,0,4,6] [] [] t187166 = true := by
  decide +kernel
def t187165 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187165_ok : checkTreeNode 11 72 13 [1,8,0,3,11,2,5,0,4,6] [12] [] t187165 = true := by
  decide +kernel
def t187164 : CertTree := (.conflictDup 1 4 7 10)
theorem t187164_ok : checkTreeNode 11 72 13 [1,8,11,3,0,2,5,12,4,6] [] [] t187164 = true := by
  decide +kernel
def t187163 : CertTree := (.conflictDup 1 3 4 7)
theorem t187163_ok : checkTreeNode 11 72 13 [1,8,11,3,12,2,5,0,4,6] [] [] t187163 = true := by
  decide +kernel
def t187162 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187162_ok : checkTreeNode 11 72 13 [1,8,11,3,0,2,5,0,4,6] [12] [] t187162 = true := by
  decide +kernel
def t187161 : CertTree := (.branch false t209550 [(4,t209551),(7,t209552)])
theorem t187161_ok : checkTreeNode 11 72 13 [1,5,9,3,0,2,8,0,4,7] [] [] t187161 = true := by
  dsimp only [t187161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209550_ok,t209551_ok,t209552_ok]
  decide +kernel
def t156169 : CertTree := (.branch false t187195 [(2,t187196),(4,t187197)])
theorem t156169_ok : checkTreeNode 11 72 12 [1,7,0,3,0,2,11,6,4,5] [] [] t156169 = true := by
  dsimp only [t156169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187195_ok,t187196_ok,t187197_ok]
  decide +kernel
def t156168 : CertTree := (.branch false t187192 [(2,t187193),(6,t187194)])
theorem t156168_ok : checkTreeNode 11 72 12 [1,7,0,3,11,2,0,6,4,5] [] [] t156168 = true := by
  dsimp only [t156168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187192_ok,t187193_ok,t187194_ok]
  decide +kernel
def t156167 : CertTree := (.branch false t187189 [(4,t187190),(6,t187191)])
theorem t156167_ok : checkTreeNode 11 72 12 [1,7,11,3,0,2,0,6,4,5] [] [] t156167 = true := by
  dsimp only [t156167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187189_ok,t187190_ok,t187191_ok]
  decide +kernel
def t156166 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t156166_ok : checkTreeNode 11 72 12 [1,7,0,3,0,2,0,6,4,5] [11] [] t156166 = true := by
  decide +kernel
def t156165 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156165_ok : checkTreeNode 11 72 12 [1,0,7,3,0,2,6,11,4,5] [] [] t156165 = true := by
  decide +kernel
def t156164 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t156164_ok : checkTreeNode 11 72 12 [1,0,7,3,11,2,6,0,4,5] [] [] t156164 = true := by
  decide +kernel
def t156163 : CertTree := (.advance 0 2 t187188)
theorem t156163_ok : checkTreeNode 11 72 12 [1,11,7,3,0,2,6,0,4,5] [] [] t156163 = true := by
  dsimp only [t156163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187188_ok]
  decide +kernel
def t156162 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156162_ok : checkTreeNode 11 72 12 [1,0,7,3,0,2,6,0,4,5] [11] [] t156162 = true := by
  decide +kernel
def t156161 : CertTree := (.branch false t187185 [(2,t187186),(4,t187187)])
theorem t156161_ok : checkTreeNode 11 72 12 [1,6,0,3,0,2,8,11,4,5] [] [] t156161 = true := by
  dsimp only [t156161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187185_ok,t187186_ok,t187187_ok]
  decide +kernel
def t156160 : CertTree := (.branch false t187182 [(2,t187183),(7,t187184)])
theorem t156160_ok : checkTreeNode 11 72 12 [1,6,0,3,11,2,8,0,4,5] [] [] t156160 = true := by
  dsimp only [t156160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187182_ok,t187183_ok,t187184_ok]
  decide +kernel
def t156159 : CertTree := (.branch false t187179 [(4,t187180),(7,t187181)])
theorem t156159_ok : checkTreeNode 11 72 12 [1,6,11,3,0,2,8,0,4,5] [] [] t156159 = true := by
  dsimp only [t156159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187179_ok,t187180_ok,t187181_ok]
  decide +kernel
def t156158 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156158_ok : checkTreeNode 11 72 12 [1,6,0,3,0,2,8,0,4,5] [11] [] t156158 = true := by
  decide +kernel
def t156157 : CertTree := (.branch false t187175 [(2,t187176),(6,t187177),(7,t187178)])
theorem t156157_ok : checkTreeNode 11 72 12 [1,6,0,3,8,2,0,0,4,5] [] [] t156157 = true := by
  dsimp only [t156157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187175_ok,t187176_ok,t187177_ok,t187178_ok]
  decide +kernel
def t156156 : CertTree := (.advance 5 7 t187174)
theorem t156156_ok : checkTreeNode 11 72 12 [1,6,8,3,0,2,10,0,4,5] [] [] t156156 = true := by
  dsimp only [t156156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187174_ok]
  decide +kernel
def t156155 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t156155_ok : checkTreeNode 11 72 12 [1,7,0,3,0,2,11,5,4,6] [] [] t156155 = true := by
  decide +kernel
def t156154 : CertTree := (.branch false t187171 [(2,t187172),(6,t187173)])
theorem t156154_ok : checkTreeNode 11 72 12 [1,7,0,3,11,2,0,5,4,6] [] [] t156154 = true := by
  dsimp only [t156154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187171_ok,t187172_ok,t187173_ok]
  decide +kernel
def t156153 : CertTree := (.branch false t187168 [(4,t187169),(6,t187170)])
theorem t156153_ok : checkTreeNode 11 72 12 [1,7,11,3,0,2,0,5,4,6] [] [] t156153 = true := by
  dsimp only [t156153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187168_ok,t187169_ok,t187170_ok]
  decide +kernel
def t156152 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t156152_ok : checkTreeNode 11 72 12 [1,7,0,3,0,2,0,5,4,6] [11] [] t156152 = true := by
  decide +kernel
def t156151 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t156151_ok : checkTreeNode 11 72 12 [1,8,0,3,0,2,5,11,4,6] [] [] t156151 = true := by
  decide +kernel
def t156150 : CertTree := (.branch false t187165 [(2,t187166),(7,t187167)])
theorem t156150_ok : checkTreeNode 11 72 12 [1,8,0,3,11,2,5,0,4,6] [] [] t156150 = true := by
  dsimp only [t156150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187165_ok,t187166_ok,t187167_ok]
  decide +kernel
def t156149 : CertTree := (.branch false t187162 [(4,t187163),(7,t187164)])
theorem t156149_ok : checkTreeNode 11 72 12 [1,8,11,3,0,2,5,0,4,6] [] [] t156149 = true := by
  dsimp only [t156149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187162_ok,t187163_ok,t187164_ok]
  decide +kernel
def t156148 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156148_ok : checkTreeNode 11 72 12 [1,8,0,3,0,2,5,0,4,6] [11] [] t156148 = true := by
  decide +kernel
def t156147 : CertTree := (.advance 2 4 t187161)
theorem t156147_ok : checkTreeNode 11 72 12 [1,5,9,3,0,2,8,0,4,7] [] [] t156147 = true := by
  dsimp only [t156147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187161_ok]
  decide +kernel
def t156146 : CertTree := (.conflictDup 1 3 7 9)
theorem t156146_ok : checkTreeNode 11 72 12 [1,5,10,3,0,2,7,11,4,8] [] [] t156146 = true := by
  decide +kernel
def t156145 : CertTree := (.conflictDup 2 4 4 6)
theorem t156145_ok : checkTreeNode 11 72 12 [1,5,10,3,11,2,7,0,4,8] [] [] t156145 = true := by
  decide +kernel
def t156144 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156144_ok : checkTreeNode 11 72 12 [1,5,10,3,0,2,7,0,4,8] [11] [] t156144 = true := by
  decide +kernel
def t118944 : CertTree := (.branch false t156166 [(2,t156167),(4,t156168),(6,t156169)])
theorem t118944_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,0,6,4,5] [] [] t118944 = true := by
  dsimp only [t118944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156166_ok,t156167_ok,t156168_ok,t156169_ok]
  decide +kernel
def t118943 : CertTree := (.branch false t156162 [(1,t156163),(4,t156164),(7,t156165)])
theorem t118943_ok : checkTreeNode 11 72 11 [1,0,7,3,0,2,6,0,4,5] [] [] t118943 = true := by
  dsimp only [t118943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156162_ok,t156163_ok,t156164_ok,t156165_ok]
  decide +kernel
def t118942 : CertTree := (.conflictDup 5 7 7 9)
theorem t118942_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,10,8,4,5] [] [] t118942 = true := by
  decide +kernel
def t118941 : CertTree := (.conflictDup 4 6 7 9)
theorem t118941_ok : checkTreeNode 11 72 11 [1,6,0,3,10,2,0,8,4,5] [] [] t118941 = true := by
  decide +kernel
def t118940 : CertTree := (.conflictDup 0 3 7 10)
theorem t118940_ok : checkTreeNode 11 72 11 [1,6,10,3,0,2,0,8,4,5] [] [] t118940 = true := by
  decide +kernel
def t118939 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t118939_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,0,8,4,5] [10] [] t118939 = true := by
  decide +kernel
def t118938 : CertTree := (.branch false t156158 [(2,t156159),(4,t156160),(7,t156161)])
theorem t118938_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,8,0,4,5] [] [] t118938 = true := by
  dsimp only [t118938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156158_ok,t156159_ok,t156160_ok,t156161_ok]
  decide +kernel
def t118937 : CertTree := (.advance 3 5 t156157)
theorem t118937_ok : checkTreeNode 11 72 11 [1,6,0,3,8,2,0,0,4,5] [] [] t118937 = true := by
  dsimp only [t118937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156157_ok]
  decide +kernel
def t118936 : CertTree := (.conflictDup 1 3 7 9)
theorem t118936_ok : checkTreeNode 11 72 11 [1,6,8,3,0,2,0,10,4,5] [] [] t118936 = true := by
  decide +kernel
def t118935 : CertTree := (.advance 2 4 t156156)
theorem t118935_ok : checkTreeNode 11 72 11 [1,6,8,3,0,2,10,0,4,5] [] [] t118935 = true := by
  dsimp only [t118935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156156_ok]
  decide +kernel
def t118934 : CertTree := (.conflictDup 0 3 3 6)
theorem t118934_ok : checkTreeNode 11 72 11 [1,6,8,3,10,2,0,0,4,5] [] [] t118934 = true := by
  decide +kernel
def t118933 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t118933_ok : checkTreeNode 11 72 11 [1,6,8,3,0,2,0,0,4,5] [10] [] t118933 = true := by
  decide +kernel
def t118932 : CertTree := (.branch false t156152 [(2,t156153),(4,t156154),(6,t156155)])
theorem t118932_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,0,5,4,6] [] [] t118932 = true := by
  dsimp only [t118932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156152_ok,t156153_ok,t156154_ok,t156155_ok]
  decide +kernel
def t118931 : CertTree := (.conflictDup 5 7 8 10)
theorem t118931_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,10,5,4,8] [] [] t118931 = true := by
  decide +kernel
def t118930 : CertTree := (.conflictDup 4 6 8 10)
theorem t118930_ok : checkTreeNode 11 72 11 [1,6,0,3,10,2,0,5,4,8] [] [] t118930 = true := by
  decide +kernel
def t118929 : CertTree := (.conflictDup 0 3 7 10)
theorem t118929_ok : checkTreeNode 11 72 11 [1,6,10,3,0,2,0,5,4,8] [] [] t118929 = true := by
  decide +kernel
def t118928 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118928_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,0,5,4,8] [10] [] t118928 = true := by
  decide +kernel
def t118927 : CertTree := (.branch false t156148 [(2,t156149),(4,t156150),(7,t156151)])
theorem t118927_ok : checkTreeNode 11 72 11 [1,8,0,3,0,2,5,0,4,6] [] [] t118927 = true := by
  dsimp only [t118927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156148_ok,t156149_ok,t156150_ok,t156151_ok]
  decide +kernel
def t118926 : CertTree := (.advance 8 10 t156147)
theorem t118926_ok : checkTreeNode 11 72 11 [1,5,9,3,0,2,8,0,4,7] [] [] t118926 = true := by
  dsimp only [t118926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156147_ok]
  decide +kernel
def t118925 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t118925_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,7,10,4,8] [] [] t118925 = true := by
  decide +kernel
def t118924 : CertTree := (.conflictDup 4 6 8 10)
theorem t118924_ok : checkTreeNode 11 72 11 [1,5,0,3,10,2,7,0,4,8] [] [] t118924 = true := by
  decide +kernel
def t118923 : CertTree := (.branch false t156144 [(4,t156145),(7,t156146)])
theorem t118923_ok : checkTreeNode 11 72 11 [1,5,10,3,0,2,7,0,4,8] [] [] t118923 = true := by
  dsimp only [t118923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156144_ok,t156145_ok,t156146_ok]
  decide +kernel
def t118922 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t118922_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,7,0,4,8] [10] [] t118922 = true := by
  decide +kernel
def t80509 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80509_ok : checkTreeNode 11 72 10 [1,0,4,0,3,2,9,8,7,6] [] [] t80509 = true := by
  decide +kernel
def t80508 : CertTree := (.conflictDup 2 4 8 10)
theorem t80508_ok : checkTreeNode 11 72 10 [1,0,4,9,3,2,0,8,7,6] [] [] t80508 = true := by
  decide +kernel
def t80507 : CertTree := (.conflictDup 1 3 8 10)
theorem t80507_ok : checkTreeNode 11 72 10 [1,9,4,0,3,2,0,8,7,6] [] [] t80507 = true := by
  decide +kernel
def t80506 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80506_ok : checkTreeNode 11 72 10 [1,0,4,0,3,2,0,8,7,6] [9] [] t80506 = true := by
  decide +kernel
def t80505 : CertTree := (.conflictDup 4 7 8 10)
theorem t80505_ok : checkTreeNode 11 72 10 [1,0,4,0,3,2,9,7,8,6] [] [] t80505 = true := by
  decide +kernel
def t80504 : CertTree := (.conflictDup 3 6 8 10)
theorem t80504_ok : checkTreeNode 11 72 10 [1,0,4,9,3,2,0,7,8,6] [] [] t80504 = true := by
  decide +kernel
def t80503 : CertTree := (.conflictDup 0 3 8 10)
theorem t80503_ok : checkTreeNode 11 72 10 [1,9,4,0,3,2,0,7,8,6] [] [] t80503 = true := by
  decide +kernel
def t80502 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80502_ok : checkTreeNode 11 72 10 [1,0,4,0,3,2,0,7,8,6] [9] [] t80502 = true := by
  decide +kernel
def t80440 : CertTree := (.advance 7 9 t118944)
theorem t80440_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,0,6,4,5] [] [] t80440 = true := by
  dsimp only [t80440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118944_ok]
  decide +kernel
def t80439 : CertTree := (.advance 2 4 t118943)
theorem t80439_ok : checkTreeNode 11 72 10 [1,0,7,3,0,2,6,0,4,5] [] [] t80439 = true := by
  dsimp only [t80439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118943_ok]
  decide +kernel
def t80438 : CertTree := (.branch false t118939 [(2,t118940),(4,t118941),(6,t118942)])
theorem t80438_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,0,8,4,5] [] [] t80438 = true := by
  dsimp only [t80438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118939_ok,t118940_ok,t118941_ok,t118942_ok]
  decide +kernel
def t80437 : CertTree := (.advance 5 7 t118938)
theorem t80437_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,8,0,4,5] [] [] t80437 = true := by
  dsimp only [t80437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118938_ok]
  decide +kernel
def t80436 : CertTree := (.advance 4 6 t118937)
theorem t80436_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,0,0,4,5] [] [] t80436 = true := by
  dsimp only [t80436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118937_ok]
  decide +kernel
def t80435 : CertTree := (.branch false t118933 [(4,t118934),(6,t118935),(7,t118936)])
theorem t80435_ok : checkTreeNode 11 72 10 [1,6,8,3,0,2,0,0,4,5] [] [] t80435 = true := by
  dsimp only [t80435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118933_ok,t118934_ok,t118935_ok,t118936_ok]
  decide +kernel
def t80434 : CertTree := (.advance 8 10 t118932)
theorem t80434_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,0,5,4,6] [] [] t80434 = true := by
  dsimp only [t80434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118932_ok]
  decide +kernel
def t80433 : CertTree := (.branch false t118928 [(2,t118929),(4,t118930),(6,t118931)])
theorem t80433_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,0,5,4,8] [] [] t80433 = true := by
  dsimp only [t80433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118928_ok,t118929_ok,t118930_ok,t118931_ok]
  decide +kernel
def t80432 : CertTree := (.advance 8 10 t118927)
theorem t80432_ok : checkTreeNode 11 72 10 [1,8,0,3,0,2,5,0,4,6] [] [] t80432 = true := by
  dsimp only [t80432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118927_ok]
  decide +kernel
def t80431 : CertTree := (.conflictDup 5 7 8 10)
theorem t80431_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,9,8,4,7] [] [] t80431 = true := by
  decide +kernel
def t80430 : CertTree := (.conflictDup 4 6 8 10)
theorem t80430_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,0,8,4,7] [] [] t80430 = true := by
  decide +kernel
def t80429 : CertTree := (.conflictDup 2 4 7 9)
theorem t80429_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,0,8,4,7] [] [] t80429 = true := by
  decide +kernel
def t80428 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80428_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,0,8,4,7] [9] [] t80428 = true := by
  decide +kernel
def t80427 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t80427_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,8,9,4,7] [] [] t80427 = true := by
  decide +kernel
def t80426 : CertTree := (.conflictDup 4 6 8 10)
theorem t80426_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,8,0,4,7] [] [] t80426 = true := by
  decide +kernel
def t80425 : CertTree := (.advance 5 7 t118926)
theorem t80425_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,8,0,4,7] [] [] t80425 = true := by
  dsimp only [t80425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118926_ok]
  decide +kernel
def t80424 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t80424_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,8,0,4,7] [9] [] t80424 = true := by
  decide +kernel
def t80423 : CertTree := (.conflictDup 5 7 7 9)
theorem t80423_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,9,7,4,8] [] [] t80423 = true := by
  decide +kernel
def t80422 : CertTree := (.conflictDup 3 5 8 10)
theorem t80422_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,0,7,4,8] [] [] t80422 = true := by
  decide +kernel
def t80421 : CertTree := (.conflictDup 2 4 8 10)
theorem t80421_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,0,7,4,8] [] [] t80421 = true := by
  decide +kernel
def t80420 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80420_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,0,7,4,8] [9] [] t80420 = true := by
  decide +kernel
def t80419 : CertTree := (.branch false t118922 [(2,t118923),(4,t118924),(7,t118925)])
theorem t80419_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,7,0,4,8] [] [] t80419 = true := by
  dsimp only [t80419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118922_ok,t118923_ok,t118924_ok,t118925_ok]
  decide +kernel
def t46854 : CertTree := (.branch false t80506 [(1,t80507),(3,t80508),(6,t80509)])
theorem t46854_ok : checkTreeNode 11 72 9 [1,0,4,0,3,2,0,8,7,6] [] [] t46854 = true := by
  dsimp only [t46854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80506_ok,t80507_ok,t80508_ok,t80509_ok]
  decide +kernel
def t46853 : CertTree := (.conflictDup 4 7 8 10)
theorem t46853_ok : checkTreeNode 11 72 9 [1,0,4,0,3,2,8,0,7,6] [] [] t46853 = true := by
  decide +kernel
def t46852 : CertTree := (.conflictDup 3 6 8 10)
theorem t46852_ok : checkTreeNode 11 72 9 [1,0,4,8,3,2,0,0,7,6] [] [] t46852 = true := by
  decide +kernel
def t46851 : CertTree := (.conflictDup 0 3 8 10)
theorem t46851_ok : checkTreeNode 11 72 9 [1,8,4,0,3,2,0,0,7,6] [] [] t46851 = true := by
  decide +kernel
def t46850 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46850_ok : checkTreeNode 11 72 9 [1,0,4,0,3,2,0,0,7,6] [8] [] t46850 = true := by
  decide +kernel
def t46849 : CertTree := (.branch false t80502 [(1,t80503),(3,t80504),(6,t80505)])
theorem t46849_ok : checkTreeNode 11 72 9 [1,0,4,0,3,2,0,7,8,6] [] [] t46849 = true := by
  dsimp only [t46849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80502_ok,t80503_ok,t80504_ok,t80505_ok]
  decide +kernel
def t46848 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46848_ok : checkTreeNode 11 72 9 [1,0,4,0,3,2,8,7,0,6] [] [] t46848 = true := by
  decide +kernel
def t46847 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t46847_ok : checkTreeNode 11 72 9 [1,0,4,8,3,2,0,7,0,6] [] [] t46847 = true := by
  decide +kernel
def t46846 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t46846_ok : checkTreeNode 11 72 9 [1,8,4,0,3,2,0,7,0,6] [] [] t46846 = true := by
  decide +kernel
def t46845 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46845_ok : checkTreeNode 11 72 9 [1,0,4,0,3,2,0,7,0,6] [8] [] t46845 = true := by
  decide +kernel
def t46790 : CertTree := (.advance 8 10 t80440)
theorem t46790_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,0,6,4,5] [] [] t46790 = true := by
  dsimp only [t46790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80440_ok]
  decide +kernel
def t46789 : CertTree := (.advance 8 10 t80439)
theorem t46789_ok : checkTreeNode 11 72 9 [1,0,7,3,0,2,6,0,4,5] [] [] t46789 = true := by
  dsimp only [t46789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80439_ok]
  decide +kernel
def t46788 : CertTree := (.advance 8 10 t80438)
theorem t46788_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,8,4,5] [] [] t46788 = true := by
  dsimp only [t46788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80438_ok]
  decide +kernel
def t46787 : CertTree := (.advance 8 10 t80437)
theorem t46787_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,8,0,4,5] [] [] t46787 = true := by
  dsimp only [t46787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80437_ok]
  decide +kernel
def t46786 : CertTree := (.advance 8 10 t80436)
theorem t46786_ok : checkTreeNode 11 72 9 [1,6,0,3,8,2,0,0,4,5] [] [] t46786 = true := by
  dsimp only [t46786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80436_ok]
  decide +kernel
def t46785 : CertTree := (.advance 8 10 t80435)
theorem t46785_ok : checkTreeNode 11 72 9 [1,6,8,3,0,2,0,0,4,5] [] [] t46785 = true := by
  dsimp only [t46785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80435_ok]
  decide +kernel
def t46784 : CertTree := (.dual 7 [(1,p 0x55320e61e39482c418820c2)] [])
theorem t46784_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,0,4,5] [8] [] t46784 = true := by
  decide +kernel
def t46783 : CertTree := (.advance 7 9 t80434)
theorem t46783_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,0,5,4,6] [] [] t46783 = true := by
  dsimp only [t46783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80434_ok]
  decide +kernel
def t46782 : CertTree := (.advance 7 9 t80433)
theorem t46782_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,5,4,8] [] [] t46782 = true := by
  dsimp only [t46782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80433_ok]
  decide +kernel
def t46781 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t46781_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,8,5,4,0] [] [] t46781 = true := by
  decide +kernel
def t46780 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t46780_ok : checkTreeNode 11 72 9 [1,6,0,3,8,2,0,5,4,0] [] [] t46780 = true := by
  decide +kernel
def t46779 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t46779_ok : checkTreeNode 11 72 9 [1,6,8,3,0,2,0,5,4,0] [] [] t46779 = true := by
  decide +kernel
def t46778 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46778_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,5,4,0] [8] [] t46778 = true := by
  decide +kernel
def t46777 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t46777_ok : checkTreeNode 11 72 9 [1,0,0,3,0,2,5,8,4,6] [] [] t46777 = true := by
  decide +kernel
def t46776 : CertTree := (.conflictDup 4 6 8 10)
theorem t46776_ok : checkTreeNode 11 72 9 [1,0,0,3,8,2,5,0,4,6] [] [] t46776 = true := by
  decide +kernel
def t46775 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t46775_ok : checkTreeNode 11 72 9 [1,0,8,3,0,2,5,0,4,6] [] [] t46775 = true := by
  decide +kernel
def t46774 : CertTree := (.advance 0 2 t80432)
theorem t46774_ok : checkTreeNode 11 72 9 [1,8,0,3,0,2,5,0,4,6] [] [] t46774 = true := by
  dsimp only [t46774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80432_ok]
  decide +kernel
def t46773 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t46773_ok : checkTreeNode 11 72 9 [1,0,0,3,0,2,5,0,4,6] [8] [] t46773 = true := by
  decide +kernel
def t46772 : CertTree := (.branch false t80428 [(2,t80429),(4,t80430),(6,t80431)])
theorem t46772_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,8,4,7] [] [] t46772 = true := by
  dsimp only [t46772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80428_ok,t80429_ok,t80430_ok,t80431_ok]
  decide +kernel
def t46771 : CertTree := (.branch false t80424 [(2,t80425),(4,t80426),(7,t80427)])
theorem t46771_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,8,0,4,7] [] [] t46771 = true := by
  dsimp only [t46771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80424_ok,t80425_ok,t80426_ok,t80427_ok]
  decide +kernel
def t46770 : CertTree := (.conflictDup 3 5 8 10)
theorem t46770_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,0,0,4,7] [] [] t46770 = true := by
  decide +kernel
def t46769 : CertTree := (.conflictDup 2 4 8 10)
theorem t46769_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,0,0,4,7] [] [] t46769 = true := by
  decide +kernel
def t46768 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46768_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,0,4,7] [8] [] t46768 = true := by
  decide +kernel
def t46767 : CertTree := (.branch false t80420 [(2,t80421),(4,t80422),(6,t80423)])
theorem t46767_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,7,4,8] [] [] t46767 = true := by
  dsimp only [t46767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80420_ok,t80421_ok,t80422_ok,t80423_ok]
  decide +kernel
def t46766 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46766_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,8,7,4,0] [] [] t46766 = true := by
  decide +kernel
def t46765 : CertTree := (.conflictDup 3 5 7 9)
theorem t46765_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,0,7,4,0] [] [] t46765 = true := by
  decide +kernel
def t46764 : CertTree := (.conflictDup 2 4 7 9)
theorem t46764_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,0,7,4,0] [] [] t46764 = true := by
  decide +kernel
def t46763 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46763_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,7,4,0] [8] [] t46763 = true := by
  decide +kernel
def t46762 : CertTree := (.advance 5 7 t80419)
theorem t46762_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,7,0,4,8] [] [] t46762 = true := by
  dsimp only [t46762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80419_ok]
  decide +kernel
def t46761 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46761_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,7,8,4,0] [] [] t46761 = true := by
  decide +kernel
def t46760 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t46760_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,7,0,4,0] [] [] t46760 = true := by
  decide +kernel
def t46759 : CertTree := (.dual 10002 [(1429,p 0x152949264a0e25061e3148),(1428,p 0xa94a488420314a)] [])
theorem t46759_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,7,0,4,0] [] [] t46759 = true := by
  decide +kernel
def t46758 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t46758_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,7,0,4,0] [8] [] t46758 = true := by
  decide +kernel
def t23404 : CertTree := (.branch false t46850 [(1,t46851),(3,t46852),(6,t46853),(7,t46854)])
theorem t23404_ok : checkTreeNode 11 72 8 [1,0,4,0,3,2,0,0,7,6] [] [] t23404 = true := by
  dsimp only [t23404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46850_ok,t46851_ok,t46852_ok,t46853_ok,t46854_ok]
  decide +kernel
def t23403 : CertTree := (.branch false t46845 [(1,t46846),(3,t46847),(6,t46848),(8,t46849)])
theorem t23403_ok : checkTreeNode 11 72 8 [1,0,4,0,3,2,0,7,0,6] [] [] t23403 = true := by
  dsimp only [t23403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46845_ok,t46846_ok,t46847_ok,t46848_ok,t46849_ok]
  decide +kernel
def t23402 : CertTree := (.dual 5002 [(80,p 0xaaa520e290614828f1c831e3882),(319,p 0xaaa520e290612828f1c83122082),(532,p 0x2a421010840e1882)] [])
theorem t23402_ok : checkTreeNode 11 72 8 [1,0,4,0,3,2,7,0,0,6] [] [] t23402 = true := by
  decide +kernel
def t23401 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t23401_ok : checkTreeNode 11 72 8 [1,0,4,7,3,2,0,0,0,6] [] [] t23401 = true := by
  decide +kernel
def t23400 : CertTree := (.dual 10001 [(417,p 0xaaaa94730939478e41862083102),(208,p 0xaaa992730839478e41862083102),(1250,p 0x5513c73982108),(2500,p 0x264210)] [])
theorem t23400_ok : checkTreeNode 11 72 8 [1,7,4,0,3,2,0,0,0,6] [] [] t23400 = true := by
  decide +kernel
def t23399 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23399_ok : checkTreeNode 11 72 8 [1,0,4,0,3,2,0,0,0,6] [7] [] t23399 = true := by
  decide +kernel
def t23358 : CertTree := (.conflictDup 5 7 8 10)
theorem t23358_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,7,6,4,5] [] [] t23358 = true := by
  decide +kernel
def t23357 : CertTree := (.conflictDup 4 6 8 10)
theorem t23357_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,0,6,4,5] [] [] t23357 = true := by
  decide +kernel
def t23356 : CertTree := (.conflictDup 2 4 7 9)
theorem t23356_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,0,6,4,5] [] [] t23356 = true := by
  decide +kernel
def t23355 : CertTree := (.advance 0 2 t46790)
theorem t23355_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,0,6,4,5] [] [] t23355 = true := by
  dsimp only [t23355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46790_ok]
  decide +kernel
def t23354 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23354_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,0,6,4,5] [7] [] t23354 = true := by
  decide +kernel
def t23353 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t23353_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,6,7,4,5] [] [] t23353 = true := by
  decide +kernel
def t23352 : CertTree := (.conflictDup 4 6 8 10)
theorem t23352_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,6,0,4,5] [] [] t23352 = true := by
  decide +kernel
def t23351 : CertTree := (.advance 5 7 t46789)
theorem t23351_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,6,0,4,5] [] [] t23351 = true := by
  dsimp only [t23351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46789_ok]
  decide +kernel
def t23350 : CertTree := (.conflictDup 0 2 5 7)
theorem t23350_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,6,0,4,5] [] [] t23350 = true := by
  decide +kernel
def t23349 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t23349_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,6,0,4,5] [7] [] t23349 = true := by
  decide +kernel
def t23348 : CertTree := (.branch false t46784 [(2,t46785),(4,t46786),(6,t46787),(7,t46788)])
theorem t23348_ok : checkTreeNode 11 72 8 [1,6,0,3,0,2,0,0,4,5] [] [] t23348 = true := by
  dsimp only [t23348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46784_ok,t46785_ok,t46786_ok,t46787_ok,t46788_ok]
  decide +kernel
def t23347 : CertTree := (.conflictDup 5 7 7 9)
theorem t23347_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,7,5,4,6] [] [] t23347 = true := by
  decide +kernel
def t23346 : CertTree := (.conflictDup 3 5 8 10)
theorem t23346_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,0,5,4,6] [] [] t23346 = true := by
  decide +kernel
def t23345 : CertTree := (.conflictDup 2 4 8 10)
theorem t23345_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,0,5,4,6] [] [] t23345 = true := by
  decide +kernel
def t23344 : CertTree := (.advance 0 2 t46783)
theorem t23344_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,0,5,4,6] [] [] t23344 = true := by
  dsimp only [t23344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46783_ok]
  decide +kernel
def t23343 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23343_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,0,5,4,6] [7] [] t23343 = true := by
  decide +kernel
def t23342 : CertTree := (.branch false t46778 [(2,t46779),(4,t46780),(6,t46781),(9,t46782)])
theorem t23342_ok : checkTreeNode 11 72 8 [1,6,0,3,0,2,0,5,4,0] [] [] t23342 = true := by
  dsimp only [t23342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46778_ok,t46779_ok,t46780_ok,t46781_ok,t46782_ok]
  decide +kernel
def t23341 : CertTree := (.branch false t46773 [(1,t46774),(2,t46775),(4,t46776),(7,t46777)])
theorem t23341_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,5,0,4,6] [] [] t23341 = true := by
  dsimp only [t23341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46773_ok,t46774_ok,t46775_ok,t46776_ok,t46777_ok]
  decide +kernel
def t23340 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t23340_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,0,7,4,6] [] [] t23340 = true := by
  decide +kernel
def t23339 : CertTree := (.dual 25 [(1,p 0x2a520e29061e39481ca3122082),(1,p 0x2a520e29061e394818a3122082),(1,p 0x2a4a0e25061e394818a3122082),(3,p 0xa1082)] [])
theorem t23339_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,7,0,4,6] [] [] t23339 = true := by
  decide +kernel
def t23338 : CertTree := (.conflictDup 3 5 8 10)
theorem t23338_ok : checkTreeNode 11 72 8 [1,0,5,3,7,2,0,0,4,6] [] [] t23338 = true := by
  decide +kernel
def t23337 : CertTree := (.conflictDup 0 2 2 4)
theorem t23337_ok : checkTreeNode 11 72 8 [1,7,5,3,0,2,0,0,4,6] [] [] t23337 = true := by
  decide +kernel
def t23336 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23336_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,0,0,4,6] [7] [] t23336 = true := by
  decide +kernel
def t23335 : CertTree := (.branch false t46768 [(2,t46769),(4,t46770),(6,t46771),(7,t46772)])
theorem t23335_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,0,4,7] [] [] t23335 = true := by
  dsimp only [t23335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46768_ok,t46769_ok,t46770_ok,t46771_ok,t46772_ok]
  decide +kernel
def t23334 : CertTree := (.branch false t46763 [(2,t46764),(4,t46765),(6,t46766),(9,t46767)])
theorem t23334_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,7,4,0] [] [] t23334 = true := by
  dsimp only [t23334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46763_ok,t46764_ok,t46765_ok,t46766_ok,t46767_ok]
  decide +kernel
def t23333 : CertTree := (.branch false t46758 [(2,t46759),(4,t46760),(7,t46761),(9,t46762)])
theorem t23333_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,7,0,4,0] [] [] t23333 = true := by
  dsimp only [t23333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46758_ok,t46759_ok,t46760_ok,t46761_ok,t46762_ok]
  decide +kernel
def t23332 : CertTree := (.dual 9999 [(714,p 0x1529492aa94730939441c834618830c2),(119,p 0x1529492a890730739439c834618830c2),(834,p 0xa5284210),(5238,p 0x5294)] [])
theorem t23332_ok : checkTreeNode 11 72 8 [1,5,0,3,7,2,0,0,4,0] [] [] t23332 = true := by
  decide +kernel
def t23331 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t23331_ok : checkTreeNode 11 72 8 [1,5,7,3,0,2,0,0,4,0] [] [] t23331 = true := by
  decide +kernel
def t23330 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t23330_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,0,4,0] [7] [] t23330 = true := by
  decide +kernel
def t9114 : CertTree := (.branch false t23399 [(1,t23400),(3,t23401),(6,t23402),(7,t23403),(8,t23404)])
theorem t9114_ok : checkTreeNode 11 72 7 [1,0,4,0,3,2,0,0,0,6] [] [] t9114 = true := by
  dsimp only [t9114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23399_ok,t23400_ok,t23401_ok,t23402_ok,t23403_ok,t23404_ok]
  decide +kernel
def t9113 : CertTree := (.dual 9998 [(714,p 0x2a529255528e614728f1c831a3082),(1429,p 0x529421080a1082)] [])
theorem t9113_ok : checkTreeNode 11 72 7 [1,0,4,0,3,2,0,0,6,0] [] [] t9113 = true := by
  decide +kernel
def t9112 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472911c831a3082),(1666,p 0x1525290a1082),(1667,p 0x2a4a52)] [])
theorem t9112_ok : checkTreeNode 11 72 7 [1,0,4,0,3,2,0,6,0,0] [] [] t9112 = true := by
  decide +kernel
def t9111 : CertTree := (.dual 10000 [(714,p 0x2aaaa520e290614828f1c831a3082),(715,p 0x55525080e1882),(3571,p 0x5294)] [])
theorem t9111_ok : checkTreeNode 11 72 7 [1,0,4,0,3,2,6,0,0,0] [] [] t9111 = true := by
  decide +kernel
def t9110 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t9110_ok : checkTreeNode 11 72 7 [1,0,4,6,3,2,0,0,0,0] [] [] t9110 = true := by
  decide +kernel
def t9109 : CertTree := (.dual 10004 [(667,p 0x2aaaa992730839478c41862083102),(1333,p 0x155533c73982108),(2000,p 0xaa64210),(3333,p 0x5294)] [])
theorem t9109_ok : checkTreeNode 11 72 7 [1,6,4,0,3,2,0,0,0,0] [] [] t9109 = true := by
  decide +kernel
def t9108 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t9108_ok : checkTreeNode 11 72 7 [1,0,4,0,3,2,0,0,0,0] [6] [] t9108 = true := by
  decide +kernel
def t9082 : CertTree := (.branch false t23354 [(1,t23355),(2,t23356),(4,t23357),(6,t23358)])
theorem t9082_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,6,4,5] [] [] t9082 = true := by
  dsimp only [t9082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23354_ok,t23355_ok,t23356_ok,t23357_ok,t23358_ok]
  decide +kernel
def t9081 : CertTree := (.branch false t23349 [(1,t23350),(2,t23351),(4,t23352),(7,t23353)])
theorem t9081_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,6,0,4,5] [] [] t9081 = true := by
  dsimp only [t9081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23349_ok,t23350_ok,t23351_ok,t23352_ok,t23353_ok]
  decide +kernel
def t9080 : CertTree := (.conflictDup 3 5 8 10)
theorem t9080_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,0,0,4,5] [] [] t9080 = true := by
  decide +kernel
def t9079 : CertTree := (.conflictDup 2 4 8 10)
theorem t9079_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,0,0,4,5] [] [] t9079 = true := by
  decide +kernel
def t9078 : CertTree := (.advance 0 2 t23348)
theorem t9078_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,0,0,4,5] [] [] t9078 = true := by
  dsimp only [t9078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23348_ok]
  decide +kernel
def t9077 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t9077_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,0,4,5] [6] [] t9077 = true := by
  decide +kernel
def t9076 : CertTree := (.branch false t23343 [(1,t23344),(2,t23345),(4,t23346),(6,t23347)])
theorem t9076_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,5,4,6] [] [] t9076 = true := by
  dsimp only [t9076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23343_ok,t23344_ok,t23345_ok,t23346_ok,t23347_ok]
  decide +kernel
def t9075 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9075_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,6,5,4,0] [] [] t9075 = true := by
  decide +kernel
def t9074 : CertTree := (.conflictDup 3 5 7 9)
theorem t9074_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,0,5,4,0] [] [] t9074 = true := by
  decide +kernel
def t9073 : CertTree := (.conflictDup 2 4 7 9)
theorem t9073_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,0,5,4,0] [] [] t9073 = true := by
  decide +kernel
def t9072 : CertTree := (.advance 0 2 t23342)
theorem t9072_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,0,5,4,0] [] [] t9072 = true := by
  dsimp only [t9072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23342_ok]
  decide +kernel
def t9071 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9071_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,5,4,0] [6] [] t9071 = true := by
  decide +kernel
def t9070 : CertTree := (.advance 5 7 t23341)
theorem t9070_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,5,0,4,6] [] [] t9070 = true := by
  dsimp only [t9070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23341_ok]
  decide +kernel
def t9069 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9069_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,5,6,4,0] [] [] t9069 = true := by
  decide +kernel
def t9068 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t9068_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,5,0,4,0] [] [] t9068 = true := by
  decide +kernel
def t9067 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t9067_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,5,0,4,0] [] [] t9067 = true := by
  decide +kernel
def t9066 : CertTree := (.conflictDup 0 2 5 7)
theorem t9066_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,5,0,4,0] [] [] t9066 = true := by
  decide +kernel
def t9065 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9065_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,5,0,4,0] [6] [] t9065 = true := by
  decide +kernel
def t9064 : CertTree := (.branch false t23336 [(1,t23337),(4,t23338),(6,t23339),(7,t23340)])
theorem t9064_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,0,0,4,6] [] [] t9064 = true := by
  dsimp only [t9064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23336_ok,t23337_ok,t23338_ok,t23339_ok,t23340_ok]
  decide +kernel
def t9063 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t9063_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,0,6,4,0] [] [] t9063 = true := by
  decide +kernel
def t9062 : CertTree := (.conflictDup 2 4 5 7)
theorem t9062_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,6,0,4,0] [] [] t9062 = true := by
  decide +kernel
def t9061 : CertTree := (.conflictDup 2 4 4 6)
theorem t9061_ok : checkTreeNode 11 72 7 [1,0,5,3,6,2,0,0,4,0] [] [] t9061 = true := by
  decide +kernel
def t9060 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a2948),(2,p 0xa94a4933c7398314a),(1,p 0xa94a4933c7398294a)] [])
theorem t9060_ok : checkTreeNode 11 72 7 [1,6,5,3,0,2,0,0,4,0] [] [] t9060 = true := by
  decide +kernel
def t9059 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9059_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,0,0,4,0] [6] [] t9059 = true := by
  decide +kernel
def t9058 : CertTree := (.branch false t23330 [(2,t23331),(4,t23332),(6,t23333),(7,t23334),(9,t23335)])
theorem t9058_ok : checkTreeNode 11 72 7 [1,5,0,3,0,2,0,0,4,0] [] [] t9058 = true := by
  dsimp only [t9058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23330_ok,t23331_ok,t23332_ok,t23333_ok,t23334_ok,t23335_ok]
  decide +kernel
def t2770 : CertTree := (.branch false t9108 [(1,t9109),(3,t9110),(6,t9111),(7,t9112),(8,t9113),(9,t9114)])
theorem t2770_ok : checkTreeNode 11 72 6 [1,0,4,0,3,2,0,0,0,0] [] [] t2770 = true := by
  dsimp only [t2770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9108_ok,t9109_ok,t9110_ok,t9111_ok,t9112_ok,t9113_ok,t9114_ok]
  decide +kernel
def t2762 : CertTree := (.branch false t9077 [(1,t9078),(2,t9079),(4,t9080),(6,t9081),(7,t9082)])
theorem t2762_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,0,4,5] [] [] t2762 = true := by
  dsimp only [t2762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9077_ok,t9078_ok,t9079_ok,t9080_ok,t9081_ok,t9082_ok]
  decide +kernel
def t2761 : CertTree := (.branch false t9071 [(1,t9072),(2,t9073),(4,t9074),(6,t9075),(9,t9076)])
theorem t2761_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,5,4,0] [] [] t2761 = true := by
  dsimp only [t2761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9071_ok,t9072_ok,t9073_ok,t9074_ok,t9075_ok,t9076_ok]
  decide +kernel
def t2760 : CertTree := (.branch false t9065 [(1,t9066),(2,t9067),(4,t9068),(7,t9069),(9,t9070)])
theorem t2760_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,5,0,4,0] [] [] t2760 = true := by
  dsimp only [t2760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9065_ok,t9066_ok,t9067_ok,t9068_ok,t9069_ok,t9070_ok]
  decide +kernel
def t2759 : CertTree := (.dual 10004 [(650,p 0x2a529255528e612728939069a3082),(73,p 0x2a529254f1ce60e728739069a3082),(606,p 0x2a52924c739c48a1082),(58,p 0xa94a48942048a1082),(607,p 0x1529490a1082)] [])
theorem t2759_ok : checkTreeNode 11 72 6 [1,0,0,3,5,2,0,0,4,0] [] [] t2759 = true := by
  decide +kernel
def t2758 : CertTree := (.branch false t9059 [(1,t9060),(4,t9061),(6,t9062),(7,t9063),(9,t9064)])
theorem t2758_ok : checkTreeNode 11 72 6 [1,0,5,3,0,2,0,0,4,0] [] [] t2758 = true := by
  dsimp only [t2758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9059_ok,t9060_ok,t9061_ok,t9062_ok,t9063_ok,t9064_ok]
  decide +kernel
def t2757 : CertTree := (.advance 0 2 t9058)
theorem t2757_ok : checkTreeNode 11 72 6 [1,5,0,3,0,2,0,0,4,0] [] [] t2757 = true := by
  dsimp only [t2757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9058_ok]
  decide +kernel
def t2756 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t2756_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,0,4,0] [5] [] t2756 = true := by
  decide +kernel
def t583 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t583_ok : checkTreeNode 11 72 5 [1,0,0,0,3,2,4,0,0,0] [] [] t583 = true := by
  decide +kernel
def t582 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t582_ok : checkTreeNode 11 72 5 [1,0,0,4,3,2,0,0,0,0] [] [] t582 = true := by
  decide +kernel
def t581 : CertTree := (.advance 4 6 t2770)
theorem t581_ok : checkTreeNode 11 72 5 [1,0,4,0,3,2,0,0,0,0] [] [] t581 = true := by
  dsimp only [t581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2770_ok]
  decide +kernel
def t580 : CertTree := (.conflictDup 0 2 4 6)
theorem t580_ok : checkTreeNode 11 72 5 [1,4,0,0,3,2,0,0,0,0] [] [] t580 = true := by
  decide +kernel
def t579 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc20e51e6962882),(2,p 0xaaaaaa41cc1ce51a5922082),(2,p 0x55554f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t579_ok : checkTreeNode 11 72 5 [1,0,0,0,3,2,0,0,0,0] [4] [] t579 = true := by
  decide +kernel
def t577 : CertTree := (.branch false t2756 [(1,t2757),(2,t2758),(4,t2759),(6,t2760),(7,t2761),(9,t2762)])
theorem t577_ok : checkTreeNode 11 72 5 [1,0,0,3,0,2,0,0,4,0] [] [] t577 = true := by
  dsimp only [t577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2756_ok,t2757_ok,t2758_ok,t2759_ok,t2760_ok,t2761_ok,t2762_ok]
  decide +kernel
end Pure11L72
