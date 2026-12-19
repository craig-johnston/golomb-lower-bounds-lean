import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201967 : CertTree := (.conflictDup 4 7 7 10)
theorem t201967_ok : checkTreeNode 12 85 15 [1,3,0,2,10,9,8,14,7,6,5] [] [] t201967 = true := by
  decide +kernel
def t201966 : CertTree := (.conflictDup 0 3 8 11)
theorem t201966_ok : checkTreeNode 12 85 15 [1,3,14,2,10,9,8,0,7,6,5] [] [] t201966 = true := by
  decide +kernel
def t201965 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201965_ok : checkTreeNode 12 85 15 [1,3,0,2,10,9,8,0,7,6,5] [14] [] t201965 = true := by
  decide +kernel
def t187490 : CertTree := (.branch false t201965 [(2,t201966),(7,t201967)])
theorem t187490_ok : checkTreeNode 12 85 14 [1,3,0,2,10,9,8,0,7,6,5] [] [] t187490 = true := by
  dsimp only [t187490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201965_ok,t201966_ok,t201967_ok]
  decide +kernel
def t159891 : CertTree := (.advance 8 10 t187490)
theorem t159891_ok : checkTreeNode 12 85 13 [1,3,0,2,10,9,8,0,7,6,5] [] [] t159891 = true := by
  dsimp only [t159891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187490_ok]
  decide +kernel
def t159890 : CertTree := (.conflictDup 3 6 8 11)
theorem t159890_ok : checkTreeNode 12 85 13 [1,3,0,2,12,7,8,9,10,6,5] [] [] t159890 = true := by
  decide +kernel
def t159889 : CertTree := (.conflictDup 0 3 8 10)
theorem t159889_ok : checkTreeNode 12 85 13 [1,3,12,2,0,7,8,9,10,6,5] [] [] t159889 = true := by
  decide +kernel
def t159888 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159888_ok : checkTreeNode 12 85 13 [1,3,0,2,0,7,8,9,10,6,5] [12] [] t159888 = true := by
  decide +kernel
def t121214 : CertTree := (.advance 3 5 t159891)
theorem t121214_ok : checkTreeNode 12 85 12 [1,3,0,2,10,9,8,0,7,6,5] [] [] t121214 = true := by
  dsimp only [t121214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159891_ok]
  decide +kernel
def t121213 : CertTree := (.branch false t159888 [(2,t159889),(4,t159890)])
theorem t121213_ok : checkTreeNode 12 85 12 [1,3,0,2,0,7,8,9,10,6,5] [] [] t121213 = true := by
  dsimp only [t121213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159888_ok,t159889_ok,t159890_ok]
  decide +kernel
def t84198 : CertTree := (.conflictDup 6 8 8 11)
theorem t84198_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,8,10,7,6,5] [] [] t84198 = true := by
  decide +kernel
def t84197 : CertTree := (.advance 9 11 t121214)
theorem t84197_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,8,0,7,6,5] [] [] t84197 = true := by
  dsimp only [t84197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121214_ok]
  decide +kernel
def t84196 : CertTree := (.conflictDup 1 3 8 10)
theorem t84196_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,8,0,7,6,5] [] [] t84196 = true := by
  decide +kernel
def t84195 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84195_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,8,0,7,6,5] [10] [] t84195 = true := by
  decide +kernel
def t84194 : CertTree := (.conflictDup 5 7 8 11)
theorem t84194_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,10,9,7,6,5] [] [] t84194 = true := by
  decide +kernel
def t84193 : CertTree := (.conflictDup 4 6 8 11)
theorem t84193_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,0,9,7,6,5] [] [] t84193 = true := by
  decide +kernel
def t84192 : CertTree := (.conflictDup 1 3 8 10)
theorem t84192_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,0,9,7,6,5] [] [] t84192 = true := by
  decide +kernel
def t84191 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84191_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,0,9,7,6,5] [10] [] t84191 = true := by
  decide +kernel
def t84190 : CertTree := (.conflictDup 5 7 7 9)
theorem t84190_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,10,7,6,5] [] [] t84190 = true := by
  decide +kernel
def t84189 : CertTree := (.conflictDup 4 6 8 11)
theorem t84189_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,9,0,7,6,5] [] [] t84189 = true := by
  decide +kernel
def t84188 : CertTree := (.conflictDup 1 3 8 10)
theorem t84188_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,9,0,7,6,5] [] [] t84188 = true := by
  decide +kernel
def t84187 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84187_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,0,7,6,5] [10] [] t84187 = true := by
  decide +kernel
def t84186 : CertTree := (.conflictDup 5 7 8 11)
theorem t84186_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,10,7,8,6,5] [] [] t84186 = true := by
  decide +kernel
def t84185 : CertTree := (.conflictDup 4 6 8 11)
theorem t84185_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,0,7,8,6,5] [] [] t84185 = true := by
  decide +kernel
def t84184 : CertTree := (.conflictDup 0 3 8 10)
theorem t84184_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,0,7,8,6,5] [] [] t84184 = true := by
  decide +kernel
def t84183 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84183_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,0,7,8,6,5] [10] [] t84183 = true := by
  decide +kernel
def t84182 : CertTree := (.conflictDup 5 7 7 9)
theorem t84182_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,8,7,10,6,5] [] [] t84182 = true := by
  decide +kernel
def t84181 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t84181_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,8,7,0,6,5] [] [] t84181 = true := by
  decide +kernel
def t84180 : CertTree := (.conflictDup 1 4 6 8)
theorem t84180_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,8,7,0,6,5] [] [] t84180 = true := by
  decide +kernel
def t84179 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84179_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,8,7,0,6,5] [10] [] t84179 = true := by
  decide +kernel
def t84178 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84178_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,10,7,9,6,5] [] [] t84178 = true := by
  decide +kernel
def t84177 : CertTree := (.conflictDup 3 6 8 11)
theorem t84177_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,0,7,9,6,5] [] [] t84177 = true := by
  decide +kernel
def t84176 : CertTree := (.conflictDup 1 4 8 10)
theorem t84176_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,0,7,9,6,5] [] [] t84176 = true := by
  decide +kernel
def t84175 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84175_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,0,7,9,6,5] [10] [] t84175 = true := by
  decide +kernel
def t84174 : CertTree := (.conflictDup 6 8 8 10)
theorem t84174_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,7,10,6,5] [] [] t84174 = true := by
  decide +kernel
def t84173 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t84173_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,9,7,0,6,5] [] [] t84173 = true := by
  decide +kernel
def t84172 : CertTree := (.conflictDup 0 4 6 8)
theorem t84172_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,9,7,0,6,5] [] [] t84172 = true := by
  decide +kernel
def t84171 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84171_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,7,0,6,5] [10] [] t84171 = true := by
  decide +kernel
def t84170 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84170_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,7,10,8,6,5] [] [] t84170 = true := by
  decide +kernel
def t84169 : CertTree := (.conflictDup 4 6 8 11)
theorem t84169_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,7,0,8,6,5] [] [] t84169 = true := by
  decide +kernel
def t84168 : CertTree := (.conflictDup 0 3 8 10)
theorem t84168_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,7,0,8,6,5] [] [] t84168 = true := by
  decide +kernel
def t84167 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84167_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,7,0,8,6,5] [10] [] t84167 = true := by
  decide +kernel
def t84166 : CertTree := (.conflictDup 5 7 8 10)
theorem t84166_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,7,8,10,6,5] [] [] t84166 = true := by
  decide +kernel
def t84165 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t84165_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,7,8,0,6,5] [] [] t84165 = true := by
  decide +kernel
def t84164 : CertTree := (.conflictDup 1 4 6 8)
theorem t84164_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,7,8,0,6,5] [] [] t84164 = true := by
  decide +kernel
def t84163 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84163_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,7,8,0,6,5] [10] [] t84163 = true := by
  decide +kernel
def t84162 : CertTree := (.conflictDup 6 8 8 10)
theorem t84162_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,7,9,10,6,5] [] [] t84162 = true := by
  decide +kernel
def t84161 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t84161_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,7,9,0,6,5] [] [] t84161 = true := by
  decide +kernel
def t84160 : CertTree := (.conflictDup 0 4 6 8)
theorem t84160_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,7,9,0,6,5] [] [] t84160 = true := by
  decide +kernel
def t84159 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84159_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,7,9,0,6,5] [10] [] t84159 = true := by
  decide +kernel
def t84158 : CertTree := (.conflictDup 6 8 8 11)
theorem t84158_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,10,9,8,6,5] [] [] t84158 = true := by
  decide +kernel
def t84157 : CertTree := (.conflictDup 3 6 8 11)
theorem t84157_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,0,9,8,6,5] [] [] t84157 = true := by
  decide +kernel
def t84156 : CertTree := (.conflictDup 0 3 8 10)
theorem t84156_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,0,9,8,6,5] [] [] t84156 = true := by
  decide +kernel
def t84155 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84155_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,0,9,8,6,5] [10] [] t84155 = true := by
  decide +kernel
def t84154 : CertTree := (.conflictDup 6 8 8 11)
theorem t84154_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,10,8,6,5] [] [] t84154 = true := by
  decide +kernel
def t84153 : CertTree := (.conflictDup 3 6 8 11)
theorem t84153_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,9,0,8,6,5] [] [] t84153 = true := by
  decide +kernel
def t84152 : CertTree := (.conflictDup 0 3 8 10)
theorem t84152_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,9,0,8,6,5] [] [] t84152 = true := by
  decide +kernel
def t84151 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84151_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,0,8,6,5] [10] [] t84151 = true := by
  decide +kernel
def t84150 : CertTree := (.conflictDup 5 7 7 9)
theorem t84150_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,10,8,9,6,5] [] [] t84150 = true := by
  decide +kernel
def t84149 : CertTree := (.conflictDup 4 6 7 9)
theorem t84149_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,0,8,9,6,5] [] [] t84149 = true := by
  decide +kernel
def t84148 : CertTree := (.conflictDup 1 4 8 10)
theorem t84148_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,0,8,9,6,5] [] [] t84148 = true := by
  decide +kernel
def t84147 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84147_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,0,8,9,6,5] [10] [] t84147 = true := by
  decide +kernel
def t84146 : CertTree := (.conflictDup 5 7 8 10)
theorem t84146_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,8,10,6,5] [] [] t84146 = true := by
  decide +kernel
def t84145 : CertTree := (.conflictDup 4 6 6 8)
theorem t84145_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,9,8,0,6,5] [] [] t84145 = true := by
  decide +kernel
def t84144 : CertTree := (.conflictDup 0 4 5 7)
theorem t84144_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,9,8,0,6,5] [] [] t84144 = true := by
  decide +kernel
def t84143 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84143_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,8,0,6,5] [10] [] t84143 = true := by
  decide +kernel
def t84142 : CertTree := (.advance 9 11 t121213)
theorem t84142_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,8,9,10,6,5] [] [] t84142 = true := by
  dsimp only [t84142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121213_ok]
  decide +kernel
def t84141 : CertTree := (.conflictDup 4 6 6 8)
theorem t84141_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,8,9,0,6,5] [] [] t84141 = true := by
  decide +kernel
def t84140 : CertTree := (.conflictDup 1 4 5 7)
theorem t84140_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,8,9,0,6,5] [] [] t84140 = true := by
  decide +kernel
def t84139 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84139_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,8,9,0,6,5] [10] [] t84139 = true := by
  decide +kernel
def t48315 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t48315_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,8,9,7,6,5] [] [] t48315 = true := by
  decide +kernel
def t48314 : CertTree := (.branch false t84195 [(2,t84196),(4,t84197),(7,t84198)])
theorem t48314_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,8,0,7,6,5] [] [] t48314 = true := by
  dsimp only [t48314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84195_ok,t84196_ok,t84197_ok,t84198_ok]
  decide +kernel
def t48313 : CertTree := (.conflictDup 3 5 9 11)
theorem t48313_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,8,0,7,6,5] [] [] t48313 = true := by
  decide +kernel
def t48312 : CertTree := (.conflictDup 2 4 9 11)
theorem t48312_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,8,0,7,6,5] [] [] t48312 = true := by
  decide +kernel
def t48311 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48311_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,8,0,7,6,5] [9] [] t48311 = true := by
  decide +kernel
def t48310 : CertTree := (.branch false t84191 [(2,t84192),(4,t84193),(6,t84194)])
theorem t48310_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,9,7,6,5] [] [] t48310 = true := by
  dsimp only [t48310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84191_ok,t84192_ok,t84193_ok,t84194_ok]
  decide +kernel
def t48309 : CertTree := (.branch false t84187 [(2,t84188),(4,t84189),(7,t84190)])
theorem t48309_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,9,0,7,6,5] [] [] t48309 = true := by
  dsimp only [t48309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84187_ok,t84188_ok,t84189_ok,t84190_ok]
  decide +kernel
def t48308 : CertTree := (.conflictDup 3 5 9 11)
theorem t48308_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,0,0,7,6,5] [] [] t48308 = true := by
  decide +kernel
def t48307 : CertTree := (.conflictDup 2 4 9 11)
theorem t48307_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,0,0,7,6,5] [] [] t48307 = true := by
  decide +kernel
def t48306 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48306_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,0,7,6,5] [9] [] t48306 = true := by
  decide +kernel
def t48305 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t48305_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,9,7,8,6,5] [] [] t48305 = true := by
  decide +kernel
def t48304 : CertTree := (.branch false t84183 [(2,t84184),(4,t84185),(6,t84186)])
theorem t48304_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,0,7,8,6,5] [] [] t48304 = true := by
  dsimp only [t48304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84183_ok,t84184_ok,t84185_ok,t84186_ok]
  decide +kernel
def t48303 : CertTree := (.conflictDup 3 5 9 11)
theorem t48303_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,0,7,8,6,5] [] [] t48303 = true := by
  decide +kernel
def t48302 : CertTree := (.conflictDup 2 4 9 11)
theorem t48302_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,0,7,8,6,5] [] [] t48302 = true := by
  decide +kernel
def t48301 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48301_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,0,7,8,6,5] [9] [] t48301 = true := by
  decide +kernel
def t48300 : CertTree := (.conflictDup 6 8 8 10)
theorem t48300_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,8,7,9,6,5] [] [] t48300 = true := by
  decide +kernel
def t48299 : CertTree := (.branch false t84179 [(2,t84180),(4,t84181),(8,t84182)])
theorem t48299_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,8,7,0,6,5] [] [] t48299 = true := by
  dsimp only [t48299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84179_ok,t84180_ok,t84181_ok,t84182_ok]
  decide +kernel
def t48298 : CertTree := (.conflictDup 3 5 9 11)
theorem t48298_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,8,7,0,6,5] [] [] t48298 = true := by
  decide +kernel
def t48297 : CertTree := (.conflictDup 2 4 9 11)
theorem t48297_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,8,7,0,6,5] [] [] t48297 = true := by
  decide +kernel
def t48296 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48296_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,8,7,0,6,5] [9] [] t48296 = true := by
  decide +kernel
def t48295 : CertTree := (.branch false t84175 [(2,t84176),(4,t84177),(6,t84178)])
theorem t48295_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,7,9,6,5] [] [] t48295 = true := by
  dsimp only [t48295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84175_ok,t84176_ok,t84177_ok,t84178_ok]
  decide +kernel
def t48294 : CertTree := (.branch false t84171 [(2,t84172),(4,t84173),(8,t84174)])
theorem t48294_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,9,7,0,6,5] [] [] t48294 = true := by
  dsimp only [t48294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84171_ok,t84172_ok,t84173_ok,t84174_ok]
  decide +kernel
def t48293 : CertTree := (.conflictDup 3 5 9 11)
theorem t48293_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,0,7,0,6,5] [] [] t48293 = true := by
  decide +kernel
def t48292 : CertTree := (.conflictDup 2 4 9 11)
theorem t48292_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,0,7,0,6,5] [] [] t48292 = true := by
  decide +kernel
def t48291 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48291_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,7,0,6,5] [9] [] t48291 = true := by
  decide +kernel
def t48290 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t48290_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,7,9,8,6,5] [] [] t48290 = true := by
  decide +kernel
def t48289 : CertTree := (.branch false t84167 [(2,t84168),(4,t84169),(7,t84170)])
theorem t48289_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,7,0,8,6,5] [] [] t48289 = true := by
  dsimp only [t48289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84167_ok,t84168_ok,t84169_ok,t84170_ok]
  decide +kernel
def t48288 : CertTree := (.conflictDup 3 5 9 11)
theorem t48288_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,7,0,8,6,5] [] [] t48288 = true := by
  decide +kernel
def t48287 : CertTree := (.conflictDup 2 4 9 11)
theorem t48287_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,7,0,8,6,5] [] [] t48287 = true := by
  decide +kernel
def t48286 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48286_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,7,0,8,6,5] [9] [] t48286 = true := by
  decide +kernel
def t48285 : CertTree := (.conflictDup 6 8 8 10)
theorem t48285_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,7,8,9,6,5] [] [] t48285 = true := by
  decide +kernel
def t48284 : CertTree := (.branch false t84163 [(2,t84164),(4,t84165),(8,t84166)])
theorem t48284_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,7,8,0,6,5] [] [] t48284 = true := by
  dsimp only [t48284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84163_ok,t84164_ok,t84165_ok,t84166_ok]
  decide +kernel
def t48283 : CertTree := (.conflictDup 3 5 9 11)
theorem t48283_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,7,8,0,6,5] [] [] t48283 = true := by
  decide +kernel
def t48282 : CertTree := (.conflictDup 2 4 9 11)
theorem t48282_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,7,8,0,6,5] [] [] t48282 = true := by
  decide +kernel
def t48281 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48281_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,7,8,0,6,5] [9] [] t48281 = true := by
  decide +kernel
def t48280 : CertTree := (.conflictDup 5 7 8 10)
theorem t48280_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,7,0,9,6,5] [] [] t48280 = true := by
  decide +kernel
def t48279 : CertTree := (.branch false t84159 [(2,t84160),(4,t84161),(8,t84162)])
theorem t48279_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,7,9,0,6,5] [] [] t48279 = true := by
  dsimp only [t48279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84159_ok,t84160_ok,t84161_ok,t84162_ok]
  decide +kernel
def t48278 : CertTree := (.conflictDup 3 5 9 11)
theorem t48278_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,7,0,0,6,5] [] [] t48278 = true := by
  decide +kernel
def t48277 : CertTree := (.conflictDup 2 4 9 11)
theorem t48277_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,7,0,0,6,5] [] [] t48277 = true := by
  decide +kernel
def t48276 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48276_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,7,0,0,6,5] [9] [] t48276 = true := by
  decide +kernel
def t48275 : CertTree := (.branch false t84155 [(2,t84156),(4,t84157),(6,t84158)])
theorem t48275_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,9,8,6,5] [] [] t48275 = true := by
  dsimp only [t48275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84155_ok,t84156_ok,t84157_ok,t84158_ok]
  decide +kernel
def t48274 : CertTree := (.branch false t84151 [(2,t84152),(4,t84153),(7,t84154)])
theorem t48274_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,9,0,8,6,5] [] [] t48274 = true := by
  dsimp only [t48274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84151_ok,t84152_ok,t84153_ok,t84154_ok]
  decide +kernel
def t48273 : CertTree := (.conflictDup 3 5 9 11)
theorem t48273_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,0,0,8,6,5] [] [] t48273 = true := by
  decide +kernel
def t48272 : CertTree := (.conflictDup 2 4 9 11)
theorem t48272_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,0,0,8,6,5] [] [] t48272 = true := by
  decide +kernel
def t48271 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48271_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,0,8,6,5] [9] [] t48271 = true := by
  decide +kernel
def t48270 : CertTree := (.branch false t84147 [(2,t84148),(4,t84149),(6,t84150)])
theorem t48270_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,8,9,6,5] [] [] t48270 = true := by
  dsimp only [t48270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84147_ok,t84148_ok,t84149_ok,t84150_ok]
  decide +kernel
def t48269 : CertTree := (.branch false t84143 [(2,t84144),(4,t84145),(8,t84146)])
theorem t48269_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,9,8,0,6,5] [] [] t48269 = true := by
  dsimp only [t48269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84143_ok,t84144_ok,t84145_ok,t84146_ok]
  decide +kernel
def t48268 : CertTree := (.conflictDup 3 5 9 11)
theorem t48268_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,0,8,0,6,5] [] [] t48268 = true := by
  decide +kernel
def t48267 : CertTree := (.conflictDup 2 4 9 11)
theorem t48267_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,0,8,0,6,5] [] [] t48267 = true := by
  decide +kernel
def t48266 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48266_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,8,0,6,5] [9] [] t48266 = true := by
  decide +kernel
def t48265 : CertTree := (.conflictDup 5 7 8 10)
theorem t48265_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,8,0,9,6,5] [] [] t48265 = true := by
  decide +kernel
def t48264 : CertTree := (.branch false t84139 [(2,t84140),(4,t84141),(8,t84142)])
theorem t48264_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,8,9,0,6,5] [] [] t48264 = true := by
  dsimp only [t48264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84139_ok,t84140_ok,t84141_ok,t84142_ok]
  decide +kernel
def t48263 : CertTree := (.conflictDup 3 5 9 11)
theorem t48263_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,8,0,0,6,5] [] [] t48263 = true := by
  decide +kernel
def t48262 : CertTree := (.conflictDup 2 4 9 11)
theorem t48262_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,8,0,0,6,5] [] [] t48262 = true := by
  decide +kernel
def t48261 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48261_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,8,0,0,6,5] [9] [] t48261 = true := by
  decide +kernel
def t24750 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t24750_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,8,7,6,5] [] [] t24750 = true := by
  decide +kernel
def t24749 : CertTree := (.branch false t48311 [(2,t48312),(4,t48313),(5,t48314),(7,t48315)])
theorem t24749_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,8,0,7,6,5] [] [] t24749 = true := by
  dsimp only [t24749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48311_ok,t48312_ok,t48313_ok,t48314_ok,t48315_ok]
  decide +kernel
def t24748 : CertTree := (.branch false t48306 [(2,t48307),(4,t48308),(6,t48309),(7,t48310)])
theorem t24748_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,0,0,7,6,5] [] [] t24748 = true := by
  dsimp only [t24748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48306_ok,t48307_ok,t48308_ok,t48309_ok,t48310_ok]
  decide +kernel
def t24747 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t24747_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,0,0,7,6,5] [] [] t24747 = true := by
  decide +kernel
def t24746 : CertTree := (.conflictDup 1 3 9 11)
theorem t24746_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,0,0,7,6,5] [] [] t24746 = true := by
  decide +kernel
def t24745 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24745_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,0,7,6,5] [8] [] t24745 = true := by
  decide +kernel
def t24744 : CertTree := (.branch false t48301 [(2,t48302),(4,t48303),(5,t48304),(6,t48305)])
theorem t24744_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,7,8,6,5] [] [] t24744 = true := by
  dsimp only [t24744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48301_ok,t48302_ok,t48303_ok,t48304_ok,t48305_ok]
  decide +kernel
def t24743 : CertTree := (.branch false t48296 [(2,t48297),(4,t48298),(5,t48299),(8,t48300)])
theorem t24743_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,8,7,0,6,5] [] [] t24743 = true := by
  dsimp only [t24743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48296_ok,t48297_ok,t48298_ok,t48299_ok,t48300_ok]
  decide +kernel
def t24742 : CertTree := (.branch false t48291 [(2,t48292),(4,t48293),(6,t48294),(8,t48295)])
theorem t24742_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,0,7,0,6,5] [] [] t24742 = true := by
  dsimp only [t24742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48291_ok,t48292_ok,t48293_ok,t48294_ok,t48295_ok]
  decide +kernel
def t24741 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24741_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,0,7,0,6,5] [] [] t24741 = true := by
  decide +kernel
def t24740 : CertTree := (.conflictDup 1 3 9 11)
theorem t24740_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,0,7,0,6,5] [] [] t24740 = true := by
  decide +kernel
def t24739 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24739_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,7,0,6,5] [8] [] t24739 = true := by
  decide +kernel
def t24738 : CertTree := (.branch false t48286 [(2,t48287),(4,t48288),(5,t48289),(7,t48290)])
theorem t24738_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,7,0,8,6,5] [] [] t24738 = true := by
  dsimp only [t24738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48286_ok,t48287_ok,t48288_ok,t48289_ok,t48290_ok]
  decide +kernel
def t24737 : CertTree := (.branch false t48281 [(2,t48282),(4,t48283),(5,t48284),(8,t48285)])
theorem t24737_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,7,8,0,6,5] [] [] t24737 = true := by
  dsimp only [t24737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48281_ok,t48282_ok,t48283_ok,t48284_ok,t48285_ok]
  decide +kernel
def t24736 : CertTree := (.branch false t48276 [(2,t48277),(4,t48278),(7,t48279),(8,t48280)])
theorem t24736_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,7,0,0,6,5] [] [] t24736 = true := by
  dsimp only [t24736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48276_ok,t48277_ok,t48278_ok,t48279_ok,t48280_ok]
  decide +kernel
def t24735 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24735_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,7,0,0,6,5] [] [] t24735 = true := by
  decide +kernel
def t24734 : CertTree := (.conflictDup 1 3 9 11)
theorem t24734_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,7,0,0,6,5] [] [] t24734 = true := by
  decide +kernel
def t24733 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24733_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,7,0,0,6,5] [8] [] t24733 = true := by
  decide +kernel
def t24732 : CertTree := (.branch false t48271 [(2,t48272),(4,t48273),(6,t48274),(7,t48275)])
theorem t24732_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,0,8,6,5] [] [] t24732 = true := by
  dsimp only [t24732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48271_ok,t48272_ok,t48273_ok,t48274_ok,t48275_ok]
  decide +kernel
def t24731 : CertTree := (.branch false t48266 [(2,t48267),(4,t48268),(6,t48269),(8,t48270)])
theorem t24731_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,8,0,6,5] [] [] t24731 = true := by
  dsimp only [t24731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48266_ok,t48267_ok,t48268_ok,t48269_ok,t48270_ok]
  decide +kernel
def t24730 : CertTree := (.branch false t48261 [(2,t48262),(4,t48263),(7,t48264),(8,t48265)])
theorem t24730_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,8,0,0,6,5] [] [] t24730 = true := by
  dsimp only [t24730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48261_ok,t48262_ok,t48263_ok,t48264_ok,t48265_ok]
  decide +kernel
def t24729 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t24729_ok : checkTreeNode 12 85 9 [1,3,0,2,8,7,0,0,0,6,5] [] [] t24729 = true := by
  decide +kernel
def t24728 : CertTree := (.conflictDup 1 3 9 11)
theorem t24728_ok : checkTreeNode 12 85 9 [1,3,8,2,0,7,0,0,0,6,5] [] [] t24728 = true := by
  decide +kernel
def t24727 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24727_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,0,0,6,5] [8] [] t24727 = true := by
  decide +kernel
def t12020 : CertTree := (.branch false t24745 [(2,t24746),(4,t24747),(5,t24748),(6,t24749),(7,t24750)])
theorem t12020_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,0,7,6,5] [] [] t12020 = true := by
  dsimp only [t12020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24745_ok,t24746_ok,t24747_ok,t24748_ok,t24749_ok,t24750_ok]
  decide +kernel
def t12019 : CertTree := (.branch false t24739 [(2,t24740),(4,t24741),(5,t24742),(6,t24743),(8,t24744)])
theorem t12019_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,7,0,6,5] [] [] t12019 = true := by
  dsimp only [t12019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24739_ok,t24740_ok,t24741_ok,t24742_ok,t24743_ok,t24744_ok]
  decide +kernel
def t12018 : CertTree := (.branch false t24733 [(2,t24734),(4,t24735),(5,t24736),(7,t24737),(8,t24738)])
theorem t12018_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,7,0,0,6,5] [] [] t12018 = true := by
  dsimp only [t12018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24733_ok,t24734_ok,t24735_ok,t24736_ok,t24737_ok,t24738_ok]
  decide +kernel
def t12017 : CertTree := (.branch false t24727 [(2,t24728),(4,t24729),(6,t24730),(7,t24731),(8,t24732)])
theorem t12017_ok : checkTreeNode 12 85 8 [1,3,0,2,0,7,0,0,0,6,5] [] [] t12017 = true := by
  dsimp only [t12017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24727_ok,t24728_ok,t24729_ok,t24730_ok,t24731_ok,t24732_ok]
  decide +kernel
def t12016 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(1,p 0x2a89e318c),(1,p 0x89e318c)] [])
theorem t12016_ok : checkTreeNode 12 85 8 [1,3,0,2,7,0,0,0,0,6,5] [] [] t12016 = true := by
  decide +kernel
def t12015 : CertTree := (.conflictDup 0 3 9 11)
theorem t12015_ok : checkTreeNode 12 85 8 [1,3,7,2,0,0,0,0,0,6,5] [] [] t12015 = true := by
  decide +kernel
def t12014 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t12014_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,0,0,6,5] [7] [] t12014 = true := by
  decide +kernel
def t5103 : CertTree := (.dual 5001 [(78,p 0x5d75d74c8314418834518828c2),(469,p 0x5d75d344731439882c518828c2),(781,p 0xba689e318c)] [])
theorem t5103_ok : checkTreeNode 12 85 7 [1,4,0,2,6,0,0,0,0,0,3] [] [] t5103 = true := by
  decide +kernel
def t5102 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t5102_ok : checkTreeNode 12 85 7 [1,4,6,2,0,0,0,0,0,0,3] [] [] t5102 = true := by
  decide +kernel
def t5101 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t5101_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,0,0,0,3] [6] [] t5101 = true := by
  decide +kernel
def t4983 : CertTree := (.branch false t12014 [(2,t12015),(4,t12016),(5,t12017),(6,t12018),(7,t12019),(8,t12020)])
theorem t4983_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,0,0,6,5] [] [] t4983 = true := by
  dsimp only [t4983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12014_ok,t12015_ok,t12016_ok,t12017_ok,t12018_ok,t12019_ok,t12020_ok]
  decide +kernel
end Pure12L85
