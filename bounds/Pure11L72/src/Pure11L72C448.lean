import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230570 : CertTree := (.conflictDup 1 5 7 10)
theorem t230570_ok : checkTreeNode 11 72 20 [1,5,9,3,13,8,2,19,7,4] [] [] t230570 = true := by
  decide +kernel
def t230569 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230569_ok : checkTreeNode 11 72 20 [1,5,9,3,13,8,2,0,7,4] [19] [] t230569 = true := by
  decide +kernel
def t230393 : CertTree := (.branch false t230569 [(7,t230570)])
theorem t230393_ok : checkTreeNode 11 72 19 [1,5,9,3,13,8,2,0,7,4] [] [] t230393 = true := by
  dsimp only [t230393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230569_ok,t230570_ok]
  decide +kernel
def t229930 : CertTree := (.advance 0 4 t230393)
theorem t229930_ok : checkTreeNode 11 72 18 [1,5,9,3,13,8,2,0,7,4] [] [] t229930 = true := by
  dsimp only [t229930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230393_ok]
  decide +kernel
def t228761 : CertTree := (.advance 1 4 t229930)
theorem t228761_ok : checkTreeNode 11 72 17 [1,5,9,3,13,8,2,0,7,4] [] [] t228761 = true := by
  dsimp only [t228761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229930_ok]
  decide +kernel
def t226322 : CertTree := (.advance 3 5 t228761)
theorem t226322_ok : checkTreeNode 11 72 16 [1,5,9,3,13,8,2,0,7,4] [] [] t226322 = true := by
  dsimp only [t226322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228761_ok]
  decide +kernel
def t221432 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221432_ok : checkTreeNode 11 72 15 [1,10,0,3,6,14,2,5,8,4] [] [] t221432 = true := by
  decide +kernel
def t221431 : CertTree := (.conflictDup 2 4 7 10)
theorem t221431_ok : checkTreeNode 11 72 15 [1,10,14,3,6,0,2,5,8,4] [] [] t221431 = true := by
  decide +kernel
def t221430 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221430_ok : checkTreeNode 11 72 15 [1,10,0,3,6,0,2,5,8,4] [14] [] t221430 = true := by
  decide +kernel
def t221429 : CertTree := (.conflictDup 4 6 6 10)
theorem t221429_ok : checkTreeNode 11 72 15 [1,11,0,3,5,14,2,7,6,4] [] [] t221429 = true := by
  decide +kernel
def t221428 : CertTree := (.conflictDup 2 4 7 10)
theorem t221428_ok : checkTreeNode 11 72 15 [1,11,14,3,5,0,2,7,6,4] [] [] t221428 = true := by
  decide +kernel
def t221427 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221427_ok : checkTreeNode 11 72 15 [1,11,0,3,5,0,2,7,6,4] [14] [] t221427 = true := by
  decide +kernel
def t221426 : CertTree := (.advance 0 3 t226322)
theorem t221426_ok : checkTreeNode 11 72 15 [1,5,9,3,13,8,2,0,7,4] [] [] t221426 = true := by
  dsimp only [t221426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226322_ok]
  decide +kernel
def t210175 : CertTree := (.branch false t221430 [(2,t221431),(5,t221432)])
theorem t210175_ok : checkTreeNode 11 72 14 [1,10,0,3,6,0,2,5,8,4] [] [] t210175 = true := by
  dsimp only [t210175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221430_ok,t221431_ok,t221432_ok]
  decide +kernel
def t210174 : CertTree := (.conflictDup 0 4 5 8)
theorem t210174_ok : checkTreeNode 11 72 14 [1,10,6,3,0,5,2,13,8,4] [] [] t210174 = true := by
  decide +kernel
def t210173 : CertTree := (.conflictDup 0 4 4 7)
theorem t210173_ok : checkTreeNode 11 72 14 [1,10,6,3,13,5,2,0,8,4] [] [] t210173 = true := by
  decide +kernel
def t210172 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210172_ok : checkTreeNode 11 72 14 [1,10,6,3,0,5,2,0,8,4] [13] [] t210172 = true := by
  decide +kernel
def t210171 : CertTree := (.branch false t221427 [(2,t221428),(5,t221429)])
theorem t210171_ok : checkTreeNode 11 72 14 [1,11,0,3,5,0,2,7,6,4] [] [] t210171 = true := by
  dsimp only [t210171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221427_ok,t221428_ok,t221429_ok]
  decide +kernel
def t210170 : CertTree := (.conflictDup 1 4 7 9)
theorem t210170_ok : checkTreeNode 11 72 14 [1,11,5,3,0,7,2,13,6,4] [] [] t210170 = true := by
  decide +kernel
def t210169 : CertTree := (.conflictDup 0 4 4 6)
theorem t210169_ok : checkTreeNode 11 72 14 [1,11,5,3,13,7,2,0,6,4] [] [] t210169 = true := by
  decide +kernel
def t210168 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210168_ok : checkTreeNode 11 72 14 [1,11,5,3,0,7,2,0,6,4] [13] [] t210168 = true := by
  decide +kernel
def t210167 : CertTree := (.conflictDup 5 7 7 9)
theorem t210167_ok : checkTreeNode 11 72 14 [1,5,0,3,9,13,2,8,7,4] [] [] t210167 = true := by
  decide +kernel
def t210166 : CertTree := (.conflictDup 0 3 7 10)
theorem t210166_ok : checkTreeNode 11 72 14 [1,5,13,3,9,0,2,8,7,4] [] [] t210166 = true := by
  decide +kernel
def t210165 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210165_ok : checkTreeNode 11 72 14 [1,5,0,3,9,0,2,8,7,4] [13] [] t210165 = true := by
  decide +kernel
def t210164 : CertTree := (.conflictDup 3 6 7 9)
theorem t210164_ok : checkTreeNode 11 72 14 [1,5,0,3,9,8,2,13,7,4] [] [] t210164 = true := by
  decide +kernel
def t210163 : CertTree := (.conflictDup 0 3 4 7)
theorem t210163_ok : checkTreeNode 11 72 14 [1,5,13,3,9,8,2,0,7,4] [] [] t210163 = true := by
  decide +kernel
def t210162 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t210162_ok : checkTreeNode 11 72 14 [1,5,0,3,9,8,2,0,7,4] [13] [] t210162 = true := by
  decide +kernel
def t210161 : CertTree := (.conflictDup 0 3 6 8)
theorem t210161_ok : checkTreeNode 11 72 14 [1,5,9,3,0,8,2,13,7,4] [] [] t210161 = true := by
  decide +kernel
def t210160 : CertTree := (.advance 1 3 t221426)
theorem t210160_ok : checkTreeNode 11 72 14 [1,5,9,3,13,8,2,0,7,4] [] [] t210160 = true := by
  dsimp only [t210160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221426_ok]
  decide +kernel
def t210159 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210159_ok : checkTreeNode 11 72 14 [1,5,9,3,0,8,2,0,7,4] [13] [] t210159 = true := by
  decide +kernel
def t210158 : CertTree := (.conflictDup 3 6 6 10)
theorem t210158_ok : checkTreeNode 11 72 14 [1,5,0,3,7,13,2,9,8,4] [] [] t210158 = true := by
  decide +kernel
def t210157 : CertTree := (.conflictDup 1 4 7 10)
theorem t210157_ok : checkTreeNode 11 72 14 [1,5,13,3,7,0,2,9,8,4] [] [] t210157 = true := by
  decide +kernel
def t210156 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210156_ok : checkTreeNode 11 72 14 [1,5,0,3,7,0,2,9,8,4] [13] [] t210156 = true := by
  decide +kernel
def t210155 : CertTree := (.conflictDup 3 7 7 9)
theorem t210155_ok : checkTreeNode 11 72 14 [1,5,0,3,7,9,2,13,8,4] [] [] t210155 = true := by
  decide +kernel
def t210154 : CertTree := (.conflictDup 1 3 4 7)
theorem t210154_ok : checkTreeNode 11 72 14 [1,5,13,3,7,9,2,0,8,4] [] [] t210154 = true := by
  decide +kernel
def t210153 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t210153_ok : checkTreeNode 11 72 14 [1,5,0,3,7,9,2,0,8,4] [13] [] t210153 = true := by
  decide +kernel
def t188209 : CertTree := (.advance 7 9 t210175)
theorem t188209_ok : checkTreeNode 11 72 13 [1,10,0,3,6,0,2,5,8,4] [] [] t188209 = true := by
  dsimp only [t188209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210175_ok]
  decide +kernel
def t188208 : CertTree := (.conflictDup 4 7 7 9)
theorem t188208_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,2,12,6,4] [] [] t188208 = true := by
  decide +kernel
def t188207 : CertTree := (.conflictDup 0 3 3 7)
theorem t188207_ok : checkTreeNode 11 72 13 [1,8,12,3,11,5,2,0,6,4] [] [] t188207 = true := by
  decide +kernel
def t188206 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188206_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,2,0,6,4] [12] [] t188206 = true := by
  decide +kernel
def t188205 : CertTree := (.conflictDup 1 4 7 10)
theorem t188205_ok : checkTreeNode 11 72 13 [1,8,11,3,0,5,2,12,6,4] [] [] t188205 = true := by
  decide +kernel
def t188204 : CertTree := (.conflictDup 1 3 4 7)
theorem t188204_ok : checkTreeNode 11 72 13 [1,8,11,3,12,5,2,0,6,4] [] [] t188204 = true := by
  decide +kernel
def t188203 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188203_ok : checkTreeNode 11 72 13 [1,8,11,3,0,5,2,0,6,4] [12] [] t188203 = true := by
  decide +kernel
def t188202 : CertTree := (.branch false t210172 [(4,t210173),(7,t210174)])
theorem t188202_ok : checkTreeNode 11 72 13 [1,10,6,3,0,5,2,0,8,4] [] [] t188202 = true := by
  dsimp only [t188202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210172_ok,t210173_ok,t210174_ok]
  decide +kernel
def t188201 : CertTree := (.advance 7 9 t210171)
theorem t188201_ok : checkTreeNode 11 72 13 [1,11,0,3,5,0,2,7,6,4] [] [] t188201 = true := by
  dsimp only [t188201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210171_ok]
  decide +kernel
def t188200 : CertTree := (.conflictDup 5 7 8 10)
theorem t188200_ok : checkTreeNode 11 72 13 [1,6,0,3,5,12,2,9,10,4] [] [] t188200 = true := by
  decide +kernel
def t188199 : CertTree := (.conflictDup 0 3 7 9)
theorem t188199_ok : checkTreeNode 11 72 13 [1,6,12,3,5,0,2,9,10,4] [] [] t188199 = true := by
  decide +kernel
def t188198 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t188198_ok : checkTreeNode 11 72 13 [1,6,0,3,5,0,2,9,10,4] [12] [] t188198 = true := by
  decide +kernel
def t188197 : CertTree := (.branch false t210168 [(4,t210169),(7,t210170)])
theorem t188197_ok : checkTreeNode 11 72 13 [1,11,5,3,0,7,2,0,6,4] [] [] t188197 = true := by
  dsimp only [t188197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210168_ok,t210169_ok,t210170_ok]
  decide +kernel
def t188196 : CertTree := (.branch false t210165 [(2,t210166),(5,t210167)])
theorem t188196_ok : checkTreeNode 11 72 13 [1,5,0,3,9,0,2,8,7,4] [] [] t188196 = true := by
  dsimp only [t188196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210165_ok,t210166_ok,t210167_ok]
  decide +kernel
def t188195 : CertTree := (.branch false t210162 [(2,t210163),(7,t210164)])
theorem t188195_ok : checkTreeNode 11 72 13 [1,5,0,3,9,8,2,0,7,4] [] [] t188195 = true := by
  dsimp only [t188195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210162_ok,t210163_ok,t210164_ok]
  decide +kernel
def t188194 : CertTree := (.branch false t210159 [(4,t210160),(7,t210161)])
theorem t188194_ok : checkTreeNode 11 72 13 [1,5,9,3,0,8,2,0,7,4] [] [] t188194 = true := by
  dsimp only [t188194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210159_ok,t210160_ok,t210161_ok]
  decide +kernel
def t188193 : CertTree := (.conflictDup 3 5 8 10)
theorem t188193_ok : checkTreeNode 11 72 13 [1,5,0,3,12,8,2,7,11,4] [] [] t188193 = true := by
  decide +kernel
def t188192 : CertTree := (.conflictDup 2 4 8 10)
theorem t188192_ok : checkTreeNode 11 72 13 [1,5,12,3,0,8,2,7,11,4] [] [] t188192 = true := by
  decide +kernel
def t188191 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188191_ok : checkTreeNode 11 72 13 [1,5,0,3,0,8,2,7,11,4] [12] [] t188191 = true := by
  decide +kernel
def t188190 : CertTree := (.conflictDup 5 7 8 10)
theorem t188190_ok : checkTreeNode 11 72 13 [1,5,0,3,8,12,2,7,10,4] [] [] t188190 = true := by
  decide +kernel
def t188189 : CertTree := (.conflictDup 0 4 7 10)
theorem t188189_ok : checkTreeNode 11 72 13 [1,5,12,3,8,0,2,7,10,4] [] [] t188189 = true := by
  decide +kernel
def t188188 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188188_ok : checkTreeNode 11 72 13 [1,5,0,3,8,0,2,7,10,4] [12] [] t188188 = true := by
  decide +kernel
def t188187 : CertTree := (.conflictDup 3 5 8 10)
theorem t188187_ok : checkTreeNode 11 72 13 [1,5,0,3,12,7,2,8,11,4] [] [] t188187 = true := by
  decide +kernel
def t188186 : CertTree := (.conflictDup 2 4 8 10)
theorem t188186_ok : checkTreeNode 11 72 13 [1,5,12,3,0,7,2,8,11,4] [] [] t188186 = true := by
  decide +kernel
def t188185 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188185_ok : checkTreeNode 11 72 13 [1,5,0,3,0,7,2,8,11,4] [12] [] t188185 = true := by
  decide +kernel
def t188184 : CertTree := (.conflictDup 6 8 8 10)
theorem t188184_ok : checkTreeNode 11 72 13 [1,5,0,3,8,7,2,12,10,4] [] [] t188184 = true := by
  decide +kernel
def t188183 : CertTree := (.conflictDup 1 3 4 7)
theorem t188183_ok : checkTreeNode 11 72 13 [1,5,12,3,8,7,2,0,10,4] [] [] t188183 = true := by
  decide +kernel
def t188182 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188182_ok : checkTreeNode 11 72 13 [1,5,0,3,8,7,2,0,10,4] [12] [] t188182 = true := by
  decide +kernel
def t188181 : CertTree := (.branch false t210156 [(2,t210157),(5,t210158)])
theorem t188181_ok : checkTreeNode 11 72 13 [1,5,0,3,7,0,2,9,8,4] [] [] t188181 = true := by
  dsimp only [t188181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210156_ok,t210157_ok,t210158_ok]
  decide +kernel
def t188180 : CertTree := (.branch false t210153 [(2,t210154),(7,t210155)])
theorem t188180_ok : checkTreeNode 11 72 13 [1,5,0,3,7,9,2,0,8,4] [] [] t188180 = true := by
  dsimp only [t188180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210153_ok,t210154_ok,t210155_ok]
  decide +kernel
def t157651 : CertTree := (.advance 8 10 t188209)
theorem t157651_ok : checkTreeNode 11 72 12 [1,10,0,3,6,0,2,5,8,4] [] [] t157651 = true := by
  dsimp only [t157651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188209_ok]
  decide +kernel
def t157650 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t157650_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,2,11,6,4] [] [] t157650 = true := by
  decide +kernel
def t157649 : CertTree := (.branch false t188206 [(2,t188207),(7,t188208)])
theorem t157649_ok : checkTreeNode 11 72 12 [1,8,0,3,11,5,2,0,6,4] [] [] t157649 = true := by
  dsimp only [t157649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188206_ok,t188207_ok,t188208_ok]
  decide +kernel
def t157648 : CertTree := (.branch false t188203 [(4,t188204),(7,t188205)])
theorem t157648_ok : checkTreeNode 11 72 12 [1,8,11,3,0,5,2,0,6,4] [] [] t157648 = true := by
  dsimp only [t157648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188203_ok,t188204_ok,t188205_ok]
  decide +kernel
def t157647 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t157647_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,2,0,6,4] [11] [] t157647 = true := by
  decide +kernel
def t157646 : CertTree := (.advance 8 10 t188202)
theorem t157646_ok : checkTreeNode 11 72 12 [1,10,6,3,0,5,2,0,8,4] [] [] t157646 = true := by
  dsimp only [t157646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188202_ok]
  decide +kernel
def t157645 : CertTree := (.conflictDup 5 7 7 9)
theorem t157645_ok : checkTreeNode 11 72 12 [1,0,0,3,5,11,2,7,6,4] [] [] t157645 = true := by
  decide +kernel
def t157644 : CertTree := (.conflictDup 2 5 6 10)
theorem t157644_ok : checkTreeNode 11 72 12 [1,0,11,3,5,0,2,7,6,4] [] [] t157644 = true := by
  decide +kernel
def t157643 : CertTree := (.advance 0 2 t188201)
theorem t157643_ok : checkTreeNode 11 72 12 [1,11,0,3,5,0,2,7,6,4] [] [] t157643 = true := by
  dsimp only [t157643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188201_ok]
  decide +kernel
def t157642 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t157642_ok : checkTreeNode 11 72 12 [1,0,0,3,5,0,2,7,6,4] [11] [] t157642 = true := by
  decide +kernel
def t157641 : CertTree := (.conflictDup 5 7 8 10)
theorem t157641_ok : checkTreeNode 11 72 12 [1,6,0,3,5,11,2,10,9,4] [] [] t157641 = true := by
  decide +kernel
def t157640 : CertTree := (.conflictDup 2 5 7 9)
theorem t157640_ok : checkTreeNode 11 72 12 [1,6,11,3,5,0,2,10,9,4] [] [] t157640 = true := by
  decide +kernel
def t157639 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t157639_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,2,10,9,4] [11] [] t157639 = true := by
  decide +kernel
def t157638 : CertTree := (.conflictDup 6 8 8 10)
theorem t157638_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,2,11,9,4] [] [] t157638 = true := by
  decide +kernel
def t157637 : CertTree := (.conflictDup 1 3 4 7)
theorem t157637_ok : checkTreeNode 11 72 12 [1,6,11,3,5,10,2,0,9,4] [] [] t157637 = true := by
  decide +kernel
def t157636 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157636_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,2,0,9,4] [11] [] t157636 = true := by
  decide +kernel
def t157635 : CertTree := (.branch false t188198 [(2,t188199),(5,t188200)])
theorem t157635_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,2,9,10,4] [] [] t157635 = true := by
  dsimp only [t157635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188198_ok,t188199_ok,t188200_ok]
  decide +kernel
def t157634 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157634_ok : checkTreeNode 11 72 12 [1,0,5,3,0,7,2,11,6,4] [] [] t157634 = true := by
  decide +kernel
def t157633 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t157633_ok : checkTreeNode 11 72 12 [1,0,5,3,11,7,2,0,6,4] [] [] t157633 = true := by
  decide +kernel
def t157632 : CertTree := (.advance 0 2 t188197)
theorem t157632_ok : checkTreeNode 11 72 12 [1,11,5,3,0,7,2,0,6,4] [] [] t157632 = true := by
  dsimp only [t157632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188197_ok]
  decide +kernel
def t157631 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157631_ok : checkTreeNode 11 72 12 [1,0,5,3,0,7,2,0,6,4] [11] [] t157631 = true := by
  decide +kernel
def t157630 : CertTree := (.advance 3 5 t188196)
theorem t157630_ok : checkTreeNode 11 72 12 [1,5,0,3,9,0,2,8,7,4] [] [] t157630 = true := by
  dsimp only [t157630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188196_ok]
  decide +kernel
def t157629 : CertTree := (.advance 3 5 t188195)
theorem t157629_ok : checkTreeNode 11 72 12 [1,5,0,3,9,8,2,0,7,4] [] [] t157629 = true := by
  dsimp only [t157629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188195_ok]
  decide +kernel
def t157628 : CertTree := (.advance 2 4 t188194)
theorem t157628_ok : checkTreeNode 11 72 12 [1,5,9,3,0,8,2,0,7,4] [] [] t157628 = true := by
  dsimp only [t157628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188194_ok]
  decide +kernel
def t157627 : CertTree := (.conflictDup 4 6 6 10)
theorem t157627_ok : checkTreeNode 11 72 12 [1,5,0,3,10,11,2,7,8,4] [] [] t157627 = true := by
  decide +kernel
def t157626 : CertTree := (.conflictDup 1 4 7 10)
theorem t157626_ok : checkTreeNode 11 72 12 [1,5,11,3,10,0,2,7,8,4] [] [] t157626 = true := by
  decide +kernel
def t157625 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157625_ok : checkTreeNode 11 72 12 [1,5,0,3,10,0,2,7,8,4] [11] [] t157625 = true := by
  decide +kernel
def t157624 : CertTree := (.branch false t188191 [(2,t188192),(4,t188193)])
theorem t157624_ok : checkTreeNode 11 72 12 [1,5,0,3,0,8,2,7,11,4] [] [] t157624 = true := by
  dsimp only [t157624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188191_ok,t188192_ok,t188193_ok]
  decide +kernel
def t157623 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t157623_ok : checkTreeNode 11 72 12 [1,5,0,3,11,8,2,7,0,4] [] [] t157623 = true := by
  decide +kernel
def t157622 : CertTree := (.conflictDup 0 3 5 8)
theorem t157622_ok : checkTreeNode 11 72 12 [1,5,11,3,0,8,2,7,0,4] [] [] t157622 = true := by
  decide +kernel
def t157621 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157621_ok : checkTreeNode 11 72 12 [1,5,0,3,0,8,2,7,0,4] [11] [] t157621 = true := by
  decide +kernel
def t157620 : CertTree := (.branch false t188188 [(2,t188189),(5,t188190)])
theorem t157620_ok : checkTreeNode 11 72 12 [1,5,0,3,8,0,2,7,10,4] [] [] t157620 = true := by
  dsimp only [t157620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188188_ok,t188189_ok,t188190_ok]
  decide +kernel
def t157619 : CertTree := (.conflictDup 4 7 7 9)
theorem t157619_ok : checkTreeNode 11 72 12 [1,5,0,3,10,7,2,11,8,4] [] [] t157619 = true := by
  decide +kernel
def t157618 : CertTree := (.conflictDup 1 4 4 7)
theorem t157618_ok : checkTreeNode 11 72 12 [1,5,11,3,10,7,2,0,8,4] [] [] t157618 = true := by
  decide +kernel
def t157617 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157617_ok : checkTreeNode 11 72 12 [1,5,0,3,10,7,2,0,8,4] [11] [] t157617 = true := by
  decide +kernel
def t157616 : CertTree := (.conflictDup 0 4 7 9)
theorem t157616_ok : checkTreeNode 11 72 12 [1,5,10,3,0,7,2,11,8,4] [] [] t157616 = true := by
  decide +kernel
def t157615 : CertTree := (.conflictDup 1 4 4 6)
theorem t157615_ok : checkTreeNode 11 72 12 [1,5,10,3,11,7,2,0,8,4] [] [] t157615 = true := by
  decide +kernel
def t157614 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157614_ok : checkTreeNode 11 72 12 [1,5,10,3,0,7,2,0,8,4] [11] [] t157614 = true := by
  decide +kernel
def t157613 : CertTree := (.branch false t188185 [(2,t188186),(4,t188187)])
theorem t157613_ok : checkTreeNode 11 72 12 [1,5,0,3,0,7,2,8,11,4] [] [] t157613 = true := by
  dsimp only [t157613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188185_ok,t188186_ok,t188187_ok]
  decide +kernel
def t157612 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t157612_ok : checkTreeNode 11 72 12 [1,5,0,3,11,7,2,8,0,4] [] [] t157612 = true := by
  decide +kernel
def t157611 : CertTree := (.conflictDup 0 3 5 8)
theorem t157611_ok : checkTreeNode 11 72 12 [1,5,11,3,0,7,2,8,0,4] [] [] t157611 = true := by
  decide +kernel
def t157610 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157610_ok : checkTreeNode 11 72 12 [1,5,0,3,0,7,2,8,0,4] [11] [] t157610 = true := by
  decide +kernel
def t157609 : CertTree := (.branch false t188182 [(2,t188183),(7,t188184)])
theorem t157609_ok : checkTreeNode 11 72 12 [1,5,0,3,8,7,2,0,10,4] [] [] t157609 = true := by
  dsimp only [t157609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188182_ok,t188183_ok,t188184_ok]
  decide +kernel
def t157608 : CertTree := (.advance 8 10 t188181)
theorem t157608_ok : checkTreeNode 11 72 12 [1,5,0,3,7,0,2,9,8,4] [] [] t157608 = true := by
  dsimp only [t157608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188181_ok]
  decide +kernel
def t157607 : CertTree := (.advance 8 10 t188180)
theorem t157607_ok : checkTreeNode 11 72 12 [1,5,0,3,7,9,2,0,8,4] [] [] t157607 = true := by
  dsimp only [t157607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188180_ok]
  decide +kernel
def t120645 : CertTree := (.conflictDup 5 7 8 10)
theorem t120645_ok : checkTreeNode 11 72 11 [1,0,0,3,6,10,2,5,8,4] [] [] t120645 = true := by
  decide +kernel
def t120644 : CertTree := (.conflictDup 2 4 7 9)
theorem t120644_ok : checkTreeNode 11 72 11 [1,0,10,3,6,0,2,5,8,4] [] [] t120644 = true := by
  decide +kernel
def t120643 : CertTree := (.advance 0 2 t157651)
theorem t120643_ok : checkTreeNode 11 72 11 [1,10,0,3,6,0,2,5,8,4] [] [] t120643 = true := by
  dsimp only [t120643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157651_ok]
  decide +kernel
def t120642 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t120642_ok : checkTreeNode 11 72 11 [1,0,0,3,6,0,2,5,8,4] [10] [] t120642 = true := by
  decide +kernel
def t120641 : CertTree := (.branch false t157647 [(2,t157648),(4,t157649),(7,t157650)])
theorem t120641_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,2,0,6,4] [] [] t120641 = true := by
  dsimp only [t120641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157647_ok,t157648_ok,t157649_ok,t157650_ok]
  decide +kernel
def t120640 : CertTree := (.conflictDup 6 8 8 10)
theorem t120640_ok : checkTreeNode 11 72 11 [1,0,6,3,0,5,2,10,8,4] [] [] t120640 = true := by
  decide +kernel
def t120639 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t120639_ok : checkTreeNode 11 72 11 [1,0,6,3,10,5,2,0,8,4] [] [] t120639 = true := by
  decide +kernel
def t120638 : CertTree := (.advance 0 2 t157646)
theorem t120638_ok : checkTreeNode 11 72 11 [1,10,6,3,0,5,2,0,8,4] [] [] t120638 = true := by
  dsimp only [t120638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157646_ok]
  decide +kernel
def t120637 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t120637_ok : checkTreeNode 11 72 11 [1,0,6,3,0,5,2,0,8,4] [10] [] t120637 = true := by
  decide +kernel
def t120636 : CertTree := (.branch false t157642 [(1,t157643),(2,t157644),(5,t157645)])
theorem t120636_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,2,7,6,4] [] [] t120636 = true := by
  dsimp only [t120636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157642_ok,t157643_ok,t157644_ok,t157645_ok]
  decide +kernel
def t120635 : CertTree := (.branch false t157639 [(2,t157640),(5,t157641)])
theorem t120635_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,2,10,9,4] [] [] t120635 = true := by
  dsimp only [t120635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157639_ok,t157640_ok,t157641_ok]
  decide +kernel
def t120634 : CertTree := (.branch false t157636 [(2,t157637),(7,t157638)])
theorem t120634_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,2,0,9,4] [] [] t120634 = true := by
  dsimp only [t120634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157636_ok,t157637_ok,t157638_ok]
  decide +kernel
def t120633 : CertTree := (.conflictDup 2 4 8 10)
theorem t120633_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,2,0,9,4] [] [] t120633 = true := by
  decide +kernel
def t120632 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120632_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,2,0,9,4] [10] [] t120632 = true := by
  decide +kernel
def t120631 : CertTree := (.advance 6 8 t157635)
theorem t120631_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,2,9,10,4] [] [] t120631 = true := by
  dsimp only [t120631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157635_ok]
  decide +kernel
def t120630 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t120630_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,2,9,0,4] [] [] t120630 = true := by
  decide +kernel
def t120629 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120629_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,2,9,0,4] [] [] t120629 = true := by
  decide +kernel
def t120628 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120628_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,2,9,0,4] [10] [] t120628 = true := by
  decide +kernel
def t120627 : CertTree := (.conflictDup 4 6 8 10)
theorem t120627_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,2,0,10,4] [] [] t120627 = true := by
  decide +kernel
def t120626 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t120626_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,2,10,0,4] [] [] t120626 = true := by
  decide +kernel
def t120625 : CertTree := (.conflictDup 1 3 4 7)
theorem t120625_ok : checkTreeNode 11 72 11 [1,6,10,3,5,9,2,0,0,4] [] [] t120625 = true := by
  decide +kernel
def t120624 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120624_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,2,0,0,4] [10] [] t120624 = true := by
  decide +kernel
def t120623 : CertTree := (.branch false t157631 [(1,t157632),(4,t157633),(7,t157634)])
theorem t120623_ok : checkTreeNode 11 72 11 [1,0,5,3,0,7,2,0,6,4] [] [] t120623 = true := by
  dsimp only [t120623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157631_ok,t157632_ok,t157633_ok,t157634_ok]
  decide +kernel
def t120622 : CertTree := (.advance 8 10 t157630)
theorem t120622_ok : checkTreeNode 11 72 11 [1,5,0,3,9,0,2,8,7,4] [] [] t120622 = true := by
  dsimp only [t120622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157630_ok]
  decide +kernel
def t120621 : CertTree := (.advance 8 10 t157629)
theorem t120621_ok : checkTreeNode 11 72 11 [1,5,0,3,9,8,2,0,7,4] [] [] t120621 = true := by
  dsimp only [t120621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157629_ok]
  decide +kernel
def t120620 : CertTree := (.advance 8 10 t157628)
theorem t120620_ok : checkTreeNode 11 72 11 [1,5,9,3,0,8,2,0,7,4] [] [] t120620 = true := by
  dsimp only [t120620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157628_ok]
  decide +kernel
def t120619 : CertTree := (.conflictDup 5 7 8 10)
theorem t120619_ok : checkTreeNode 11 72 11 [1,5,0,3,0,10,2,7,8,4] [] [] t120619 = true := by
  decide +kernel
def t120618 : CertTree := (.branch false t157625 [(2,t157626),(5,t157627)])
theorem t120618_ok : checkTreeNode 11 72 11 [1,5,0,3,10,0,2,7,8,4] [] [] t120618 = true := by
  dsimp only [t120618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157625_ok,t157626_ok,t157627_ok]
  decide +kernel
def t120617 : CertTree := (.conflictDup 0 4 7 10)
theorem t120617_ok : checkTreeNode 11 72 11 [1,5,10,3,0,0,2,7,8,4] [] [] t120617 = true := by
  decide +kernel
def t120616 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120616_ok : checkTreeNode 11 72 11 [1,5,0,3,0,0,2,7,8,4] [10] [] t120616 = true := by
  decide +kernel
def t120615 : CertTree := (.branch false t157621 [(2,t157622),(4,t157623),(8,t157624)])
theorem t120615_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,2,7,0,4] [] [] t120615 = true := by
  dsimp only [t120615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157621_ok,t157622_ok,t157623_ok,t157624_ok]
  decide +kernel
def t120614 : CertTree := (.advance 3 5 t157620)
theorem t120614_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,2,7,10,4] [] [] t120614 = true := by
  dsimp only [t120614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157620_ok]
  decide +kernel
def t120613 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120613_ok : checkTreeNode 11 72 11 [1,5,0,3,8,10,2,7,0,4] [] [] t120613 = true := by
  decide +kernel
def t120612 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120612_ok : checkTreeNode 11 72 11 [1,5,10,3,8,0,2,7,0,4] [] [] t120612 = true := by
  decide +kernel
def t120611 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120611_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,2,7,0,4] [10] [] t120611 = true := by
  decide +kernel
def t120610 : CertTree := (.conflictDup 6 8 8 10)
theorem t120610_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,2,10,8,4] [] [] t120610 = true := by
  decide +kernel
def t120609 : CertTree := (.branch false t157617 [(2,t157618),(7,t157619)])
theorem t120609_ok : checkTreeNode 11 72 11 [1,5,0,3,10,7,2,0,8,4] [] [] t120609 = true := by
  dsimp only [t120609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157617_ok,t157618_ok,t157619_ok]
  decide +kernel
def t120608 : CertTree := (.branch false t157614 [(4,t157615),(7,t157616)])
theorem t120608_ok : checkTreeNode 11 72 11 [1,5,10,3,0,7,2,0,8,4] [] [] t120608 = true := by
  dsimp only [t120608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157614_ok,t157615_ok,t157616_ok]
  decide +kernel
def t120607 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t120607_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,2,0,8,4] [10] [] t120607 = true := by
  decide +kernel
def t120606 : CertTree := (.branch false t157610 [(2,t157611),(4,t157612),(8,t157613)])
theorem t120606_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,2,8,0,4] [] [] t120606 = true := by
  dsimp only [t120606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157610_ok,t157611_ok,t157612_ok,t157613_ok]
  decide +kernel
def t120605 : CertTree := (.advance 3 5 t157609)
theorem t120605_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,2,0,10,4] [] [] t120605 = true := by
  dsimp only [t120605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157609_ok]
  decide +kernel
def t120604 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t120604_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,2,10,0,4] [] [] t120604 = true := by
  decide +kernel
def t120603 : CertTree := (.conflictDup 1 3 4 6)
theorem t120603_ok : checkTreeNode 11 72 11 [1,5,10,3,8,7,2,0,0,4] [] [] t120603 = true := by
  decide +kernel
def t120602 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120602_ok : checkTreeNode 11 72 11 [1,5,0,3,8,7,2,0,0,4] [10] [] t120602 = true := by
  decide +kernel
def t120601 : CertTree := (.advance 6 8 t157608)
theorem t120601_ok : checkTreeNode 11 72 11 [1,5,0,3,7,0,2,9,8,4] [] [] t120601 = true := by
  dsimp only [t120601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157608_ok]
  decide +kernel
def t120600 : CertTree := (.advance 5 7 t157607)
theorem t120600_ok : checkTreeNode 11 72 11 [1,5,0,3,7,9,2,0,8,4] [] [] t120600 = true := by
  dsimp only [t120600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157607_ok]
  decide +kernel
def t82089 : CertTree := (.branch false t120642 [(1,t120643),(2,t120644),(5,t120645)])
theorem t82089_ok : checkTreeNode 11 72 10 [1,0,0,3,6,0,2,5,8,4] [] [] t82089 = true := by
  dsimp only [t82089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120642_ok,t120643_ok,t120644_ok,t120645_ok]
  decide +kernel
def t82088 : CertTree := (.conflictDup 2 4 6 8)
theorem t82088_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,2,9,6,4] [] [] t82088 = true := by
  decide +kernel
def t82087 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t82087_ok : checkTreeNode 11 72 10 [1,0,8,3,9,5,2,0,6,4] [] [] t82087 = true := by
  decide +kernel
def t82086 : CertTree := (.conflictDup 0 2 8 10)
theorem t82086_ok : checkTreeNode 11 72 10 [1,9,8,3,0,5,2,0,6,4] [] [] t82086 = true := by
  decide +kernel
def t82085 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82085_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,2,0,6,4] [9] [] t82085 = true := by
  decide +kernel
def t82084 : CertTree := (.advance 8 10 t120641)
theorem t82084_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,2,0,6,4] [] [] t82084 = true := by
  dsimp only [t82084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120641_ok]
  decide +kernel
def t82083 : CertTree := (.branch false t120637 [(1,t120638),(4,t120639),(7,t120640)])
theorem t82083_ok : checkTreeNode 11 72 10 [1,0,6,3,0,5,2,0,8,4] [] [] t82083 = true := by
  dsimp only [t82083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120637_ok,t120638_ok,t120639_ok,t120640_ok]
  decide +kernel
def t82082 : CertTree := (.advance 8 10 t120636)
theorem t82082_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,2,7,6,4] [] [] t82082 = true := by
  dsimp only [t82082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120636_ok]
  decide +kernel
def t82081 : CertTree := (.branch false t120632 [(2,t120633),(5,t120634),(7,t120635)])
theorem t82081_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,2,0,9,4] [] [] t82081 = true := by
  dsimp only [t82081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120632_ok,t120633_ok,t120634_ok,t120635_ok]
  decide +kernel
def t82080 : CertTree := (.branch false t120628 [(2,t120629),(5,t120630),(8,t120631)])
theorem t82080_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,2,9,0,4] [] [] t82080 = true := by
  dsimp only [t82080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120628_ok,t120629_ok,t120630_ok,t120631_ok]
  decide +kernel
def t82079 : CertTree := (.branch false t120624 [(2,t120625),(7,t120626),(8,t120627)])
theorem t82079_ok : checkTreeNode 11 72 10 [1,6,0,3,5,9,2,0,0,4] [] [] t82079 = true := by
  dsimp only [t82079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120624_ok,t120625_ok,t120626_ok,t120627_ok]
  decide +kernel
def t82078 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t82078_ok : checkTreeNode 11 72 10 [1,6,9,3,5,0,2,0,0,4] [] [] t82078 = true := by
  decide +kernel
def t82077 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t82077_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,2,0,0,4] [9] [] t82077 = true := by
  decide +kernel
def t82076 : CertTree := (.advance 8 10 t120623)
theorem t82076_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,2,0,6,4] [] [] t82076 = true := by
  dsimp only [t82076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120623_ok]
  decide +kernel
def t82075 : CertTree := (.conflictDup 5 7 8 10)
theorem t82075_ok : checkTreeNode 11 72 10 [1,5,0,3,0,9,2,8,7,4] [] [] t82075 = true := by
  decide +kernel
def t82074 : CertTree := (.advance 6 8 t120622)
theorem t82074_ok : checkTreeNode 11 72 10 [1,5,0,3,9,0,2,8,7,4] [] [] t82074 = true := by
  dsimp only [t82074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120622_ok]
  decide +kernel
def t82073 : CertTree := (.conflictDup 0 3 7 9)
theorem t82073_ok : checkTreeNode 11 72 10 [1,5,9,3,0,0,2,8,7,4] [] [] t82073 = true := by
  decide +kernel
def t82072 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t82072_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,2,8,7,4] [9] [] t82072 = true := by
  decide +kernel
def t82071 : CertTree := (.conflictDup 6 8 8 10)
theorem t82071_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,2,9,7,4] [] [] t82071 = true := by
  decide +kernel
def t82070 : CertTree := (.advance 5 7 t120621)
theorem t82070_ok : checkTreeNode 11 72 10 [1,5,0,3,9,8,2,0,7,4] [] [] t82070 = true := by
  dsimp only [t82070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120621_ok]
  decide +kernel
def t82069 : CertTree := (.advance 5 7 t120620)
theorem t82069_ok : checkTreeNode 11 72 10 [1,5,9,3,0,8,2,0,7,4] [] [] t82069 = true := by
  dsimp only [t82069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120620_ok]
  decide +kernel
def t82068 : CertTree := (.dual 10001 [(641,p 0x2a520e290622394834518828c2),(385,p 0x2a520e21061e31482c418820c2),(128,p 0x29081a31482c418820c2)] [])
theorem t82068_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,2,0,7,4] [9] [] t82068 = true := by
  decide +kernel
def t82067 : CertTree := (.branch false t120616 [(2,t120617),(4,t120618),(5,t120619)])
theorem t82067_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,2,7,8,4] [] [] t82067 = true := by
  dsimp only [t82067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120616_ok,t120617_ok,t120618_ok,t120619_ok]
  decide +kernel
def t82066 : CertTree := (.advance 5 7 t120615)
theorem t82066_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,2,7,0,4] [] [] t82066 = true := by
  dsimp only [t82066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120615_ok]
  decide +kernel
def t82065 : CertTree := (.branch false t120611 [(2,t120612),(5,t120613),(8,t120614)])
theorem t82065_ok : checkTreeNode 11 72 10 [1,5,0,3,8,0,2,7,0,4] [] [] t82065 = true := by
  dsimp only [t82065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120611_ok,t120612_ok,t120613_ok,t120614_ok]
  decide +kernel
def t82064 : CertTree := (.branch false t120607 [(2,t120608),(4,t120609),(7,t120610)])
theorem t82064_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,2,0,8,4] [] [] t82064 = true := by
  dsimp only [t82064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120607_ok,t120608_ok,t120609_ok,t120610_ok]
  decide +kernel
def t82063 : CertTree := (.advance 6 8 t120606)
theorem t82063_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,2,8,0,4] [] [] t82063 = true := by
  dsimp only [t82063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120606_ok]
  decide +kernel
def t82062 : CertTree := (.branch false t120602 [(2,t120603),(7,t120604),(8,t120605)])
theorem t82062_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,2,0,0,4] [] [] t82062 = true := by
  dsimp only [t82062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120602_ok,t120603_ok,t120604_ok,t120605_ok]
  decide +kernel
def t82061 : CertTree := (.advance 3 5 t120601)
theorem t82061_ok : checkTreeNode 11 72 10 [1,5,0,3,7,0,2,9,8,4] [] [] t82061 = true := by
  dsimp only [t82061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120601_ok]
  decide +kernel
def t82060 : CertTree := (.advance 3 5 t120600)
theorem t82060_ok : checkTreeNode 11 72 10 [1,5,0,3,7,9,2,0,8,4] [] [] t82060 = true := by
  dsimp only [t82060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120600_ok]
  decide +kernel
def t82059 : CertTree := (.conflictDup 2 4 8 10)
theorem t82059_ok : checkTreeNode 11 72 10 [1,5,9,3,7,0,2,0,8,4] [] [] t82059 = true := by
  decide +kernel
def t82058 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t82058_ok : checkTreeNode 11 72 10 [1,5,0,3,7,0,2,0,8,4] [9] [] t82058 = true := by
  decide +kernel
def t48212 : CertTree := (.advance 3 5 t82089)
theorem t48212_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,2,5,8,4] [] [] t48212 = true := by
  dsimp only [t48212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82089_ok]
  decide +kernel
def t48211 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t48211_ok : checkTreeNode 11 72 9 [1,0,0,3,6,8,2,5,0,4] [] [] t48211 = true := by
  decide +kernel
def t48210 : CertTree := (.dual 40 [(2,p 0x54a4a0524e4c8314418818c3162882),(3,p 0x2a5250292722398a18c4162882),(8,p 0x4a52)] [])
theorem t48210_ok : checkTreeNode 11 72 9 [1,0,8,3,6,0,2,5,0,4] [] [] t48210 = true := by
  decide +kernel
def t48209 : CertTree := (.conflictDup 0 2 3 5)
theorem t48209_ok : checkTreeNode 11 72 9 [1,8,0,3,6,0,2,5,0,4] [] [] t48209 = true := by
  decide +kernel
def t48208 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48208_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,2,5,0,4] [8] [] t48208 = true := by
  decide +kernel
def t48207 : CertTree := (.conflictDup 6 8 8 10)
theorem t48207_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,2,8,6,4] [] [] t48207 = true := by
  decide +kernel
def t48206 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t48206_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,2,0,6,4] [] [] t48206 = true := by
  decide +kernel
def t48205 : CertTree := (.branch false t82085 [(1,t82086),(4,t82087),(7,t82088)])
theorem t48205_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,2,0,6,4] [] [] t48205 = true := by
  dsimp only [t48205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82085_ok,t82086_ok,t82087_ok,t82088_ok]
  decide +kernel
def t48204 : CertTree := (.advance 0 2 t82084)
theorem t48204_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,2,0,6,4] [] [] t48204 = true := by
  dsimp only [t48204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82084_ok]
  decide +kernel
def t48203 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t48203_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,2,0,6,4] [8] [] t48203 = true := by
  decide +kernel
def t48202 : CertTree := (.advance 2 4 t82083)
theorem t48202_ok : checkTreeNode 11 72 9 [1,0,6,3,0,5,2,0,8,4] [] [] t48202 = true := by
  dsimp only [t48202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82083_ok]
  decide +kernel
def t48201 : CertTree := (.dual 10 [(1,p 0x54a4a0524e292622394818a3122082),(1,p 0x525214a50e1882)] [])
theorem t48201_ok : checkTreeNode 11 72 9 [1,0,6,3,0,5,2,8,0,4] [] [] t48201 = true := by
  decide +kernel
def t48200 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48200_ok : checkTreeNode 11 72 9 [1,0,6,3,8,5,2,0,0,4] [] [] t48200 = true := by
  decide +kernel
def t48199 : CertTree := (.conflictDup 0 2 2 4)
theorem t48199_ok : checkTreeNode 11 72 9 [1,8,6,3,0,5,2,0,0,4] [] [] t48199 = true := by
  decide +kernel
def t48198 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48198_ok : checkTreeNode 11 72 9 [1,0,6,3,0,5,2,0,0,4] [8] [] t48198 = true := by
  decide +kernel
def t48197 : CertTree := (.advance 6 8 t82082)
theorem t48197_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,2,7,6,4] [] [] t48197 = true := by
  dsimp only [t48197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82082_ok]
  decide +kernel
def t48196 : CertTree := (.branch false t82077 [(2,t82078),(5,t82079),(7,t82080),(8,t82081)])
theorem t48196_ok : checkTreeNode 11 72 9 [1,6,0,3,5,0,2,0,0,4] [] [] t48196 = true := by
  dsimp only [t48196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82077_ok,t82078_ok,t82079_ok,t82080_ok,t82081_ok]
  decide +kernel
def t48195 : CertTree := (.advance 5 7 t82076)
theorem t48195_ok : checkTreeNode 11 72 9 [1,0,5,3,0,7,2,0,6,4] [] [] t48195 = true := by
  dsimp only [t48195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82076_ok]
  decide +kernel
def t48194 : CertTree := (.branch false t82072 [(2,t82073),(4,t82074),(5,t82075)])
theorem t48194_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,2,8,7,4] [] [] t48194 = true := by
  dsimp only [t48194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82072_ok,t82073_ok,t82074_ok,t82075_ok]
  decide +kernel
def t48193 : CertTree := (.branch false t82068 [(2,t82069),(4,t82070),(7,t82071)])
theorem t48193_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,2,0,7,4] [] [] t48193 = true := by
  dsimp only [t48193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82068_ok,t82069_ok,t82070_ok,t82071_ok]
  decide +kernel
def t48192 : CertTree := (.conflictDup 3 5 8 10)
theorem t48192_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,2,0,7,4] [] [] t48192 = true := by
  decide +kernel
def t48191 : CertTree := (.conflictDup 2 4 8 10)
theorem t48191_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,2,0,7,4] [] [] t48191 = true := by
  decide +kernel
def t48190 : CertTree := (.dual 8 [(1,p 0x54a41c89e31482c418820c2),(1,p 0x10840d2c529018c6)] [])
theorem t48190_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,2,0,7,4] [8] [] t48190 = true := by
  decide +kernel
def t48189 : CertTree := (.advance 6 8 t82067)
theorem t48189_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,2,7,8,4] [] [] t48189 = true := by
  dsimp only [t48189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82067_ok]
  decide +kernel
def t48188 : CertTree := (.advance 6 8 t82066)
theorem t48188_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,2,7,0,4] [] [] t48188 = true := by
  dsimp only [t48188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82066_ok]
  decide +kernel
def t48187 : CertTree := (.advance 6 8 t82065)
theorem t48187_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,2,7,0,4] [] [] t48187 = true := by
  dsimp only [t48187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82065_ok]
  decide +kernel
def t48186 : CertTree := (.dual 9999 [(833,p 0x54a4a0524e44f18a40a51852882942),(1111,p 0xa92940949c8962948),(556,p 0x94a48962948)] [])
theorem t48186_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,2,7,0,4] [] [] t48186 = true := by
  decide +kernel
def t48185 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t48185_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,2,7,0,4] [8] [] t48185 = true := by
  decide +kernel
def t48184 : CertTree := (.advance 5 7 t82064)
theorem t48184_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,2,0,8,4] [] [] t48184 = true := by
  dsimp only [t48184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82064_ok]
  decide +kernel
def t48183 : CertTree := (.advance 5 7 t82063)
theorem t48183_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,2,8,0,4] [] [] t48183 = true := by
  dsimp only [t48183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82063_ok]
  decide +kernel
def t48182 : CertTree := (.advance 5 7 t82062)
theorem t48182_ok : checkTreeNode 11 72 9 [1,5,0,3,8,7,2,0,0,4] [] [] t48182 = true := by
  dsimp only [t48182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82062_ok]
  decide +kernel
def t48181 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t48181_ok : checkTreeNode 11 72 9 [1,5,8,3,0,7,2,0,0,4] [] [] t48181 = true := by
  decide +kernel
def t48180 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t48180_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,2,0,0,4] [8] [] t48180 = true := by
  decide +kernel
def t48179 : CertTree := (.branch false t82058 [(2,t82059),(5,t82060),(7,t82061)])
theorem t48179_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,2,0,8,4] [] [] t48179 = true := by
  dsimp only [t48179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82058_ok,t82059_ok,t82060_ok,t82061_ok]
  decide +kernel
def t48178 : CertTree := (.conflictDup 3 5 6 8)
theorem t48178_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,2,8,0,4] [] [] t48178 = true := by
  decide +kernel
def t48177 : CertTree := (.conflictDup 3 5 5 7)
theorem t48177_ok : checkTreeNode 11 72 9 [1,5,0,3,7,8,2,0,0,4] [] [] t48177 = true := by
  decide +kernel
def t48176 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48176_ok : checkTreeNode 11 72 9 [1,5,8,3,7,0,2,0,0,4] [] [] t48176 = true := by
  decide +kernel
def t48175 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48175_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,2,0,0,4] [8] [] t48175 = true := by
  decide +kernel
def t24302 : CertTree := (.branch false t48208 [(1,t48209),(2,t48210),(5,t48211),(8,t48212)])
theorem t24302_ok : checkTreeNode 11 72 8 [1,0,0,3,6,0,2,5,0,4] [] [] t24302 = true := by
  dsimp only [t24302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48208_ok,t48209_ok,t48210_ok,t48211_ok,t48212_ok]
  decide +kernel
def t24301 : CertTree := (.branch false t48203 [(1,t48204),(2,t48205),(4,t48206),(7,t48207)])
theorem t24301_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,2,0,6,4] [] [] t24301 = true := by
  dsimp only [t24301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48203_ok,t48204_ok,t48205_ok,t48206_ok,t48207_ok]
  decide +kernel
def t24300 : CertTree := (.branch false t48198 [(1,t48199),(4,t48200),(7,t48201),(8,t48202)])
theorem t24300_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,2,0,0,4] [] [] t24300 = true := by
  dsimp only [t24300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48198_ok,t48199_ok,t48200_ok,t48201_ok,t48202_ok]
  decide +kernel
def t24299 : CertTree := (.advance 3 5 t48197)
theorem t24299_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,2,7,6,4] [] [] t24299 = true := by
  dsimp only [t24299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48197_ok]
  decide +kernel
def t24298 : CertTree := (.dual 10001 [(313,p 0x2a520e290614828941079a3082),(312,p 0x15290714830a41479a3082),(1875,p 0x842038a1082)] [])
theorem t24298_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,2,0,6,4] [] [] t24298 = true := by
  decide +kernel
def t24297 : CertTree := (.conflictDup 2 4 8 10)
theorem t24297_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,2,0,6,4] [] [] t24297 = true := by
  decide +kernel
def t24296 : CertTree := (.conflictDup 0 2 3 5)
theorem t24296_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,2,0,6,4] [] [] t24296 = true := by
  decide +kernel
def t24295 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t24295_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,2,0,6,4] [7] [] t24295 = true := by
  decide +kernel
def t24294 : CertTree := (.advance 3 5 t48196)
theorem t24294_ok : checkTreeNode 11 72 8 [1,6,0,3,5,0,2,0,0,4] [] [] t24294 = true := by
  dsimp only [t24294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48196_ok]
  decide +kernel
def t24293 : CertTree := (.dual 10002 [(714,p 0x99e314814a3122082),(715,p 0x89a314814a3122082),(714,p 0x796294814a30a1082)] [])
theorem t24293_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,2,7,6,4] [] [] t24293 = true := by
  decide +kernel
def t24292 : CertTree := (.advance 2 4 t48195)
theorem t24292_ok : checkTreeNode 11 72 8 [1,0,5,3,0,7,2,0,6,4] [] [] t24292 = true := by
  dsimp only [t24292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48195_ok]
  decide +kernel
def t24291 : CertTree := (.conflictDup 3 5 8 10)
theorem t24291_ok : checkTreeNode 11 72 8 [1,0,5,3,7,0,2,0,6,4] [] [] t24291 = true := by
  decide +kernel
def t24290 : CertTree := (.conflictDup 0 2 2 4)
theorem t24290_ok : checkTreeNode 11 72 8 [1,7,5,3,0,0,2,0,6,4] [] [] t24290 = true := by
  decide +kernel
def t24289 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24289_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,2,0,6,4] [7] [] t24289 = true := by
  decide +kernel
def t24288 : CertTree := (.branch false t48190 [(2,t48191),(4,t48192),(5,t48193),(7,t48194)])
theorem t24288_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,2,0,7,4] [] [] t24288 = true := by
  dsimp only [t24288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48190_ok,t48191_ok,t48192_ok,t48193_ok,t48194_ok]
  decide +kernel
def t24287 : CertTree := (.branch false t48185 [(2,t48186),(4,t48187),(5,t48188),(8,t48189)])
theorem t24287_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,2,7,0,4] [] [] t24287 = true := by
  dsimp only [t24287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48185_ok,t48186_ok,t48187_ok,t48188_ok,t48189_ok]
  decide +kernel
def t24286 : CertTree := (.branch false t48180 [(2,t48181),(4,t48182),(7,t48183),(8,t48184)])
theorem t24286_ok : checkTreeNode 11 72 8 [1,5,0,3,0,7,2,0,0,4] [] [] t24286 = true := by
  dsimp only [t24286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48180_ok,t48181_ok,t48182_ok,t48183_ok,t48184_ok]
  decide +kernel
def t24285 : CertTree := (.branch false t48175 [(2,t48176),(5,t48177),(7,t48178),(8,t48179)])
theorem t24285_ok : checkTreeNode 11 72 8 [1,5,0,3,7,0,2,0,0,4] [] [] t24285 = true := by
  dsimp only [t24285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48175_ok,t48176_ok,t48177_ok,t48178_ok,t48179_ok]
  decide +kernel
def t24284 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24284_ok : checkTreeNode 11 72 8 [1,5,7,3,0,0,2,0,0,4] [] [] t24284 = true := by
  decide +kernel
def t24283 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t24283_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,2,0,0,4] [7] [] t24283 = true := by
  decide +kernel
def t9675 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t9675_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,5,6,4] [] [] t9675 = true := by
  decide +kernel
def t9674 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t9674_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,2,5,0,4] [] [] t9674 = true := by
  decide +kernel
def t9673 : CertTree := (.advance 6 8 t24302)
theorem t9673_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,2,5,0,4] [] [] t9673 = true := by
  dsimp only [t9673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24302_ok]
  decide +kernel
def t9672 : CertTree := (.dual 10000 [(263,p 0xa94940a49caa241481ca3162882),(1316,p 0xa94940a49c89a314814a3122082)] [])
theorem t9672_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,2,5,0,4] [] [] t9672 = true := by
  decide +kernel
def t9671 : CertTree := (.conflictDup 0 2 6 8)
theorem t9671_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,2,5,0,4] [] [] t9671 = true := by
  decide +kernel
def t9670 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9670_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,5,0,4] [6] [] t9670 = true := by
  decide +kernel
def t9669 : CertTree := (.advance 5 7 t24301)
theorem t9669_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,2,0,6,4] [] [] t9669 = true := by
  dsimp only [t9669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24301_ok]
  decide +kernel
def t9668 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t9668_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,2,6,0,4] [] [] t9668 = true := by
  decide +kernel
def t9667 : CertTree := (.dual 10001 [(304,p 0xaaa520e290614828841079e3882),(237,p 0x555290714830a4147922082),(168,p 0x555290714830841448e1882),(507,p 0x2a890838841838e1882),(1115,p 0xa4a438a1082)] [])
theorem t9667_ok : checkTreeNode 11 72 7 [1,0,0,3,6,5,2,0,0,4] [] [] t9667 = true := by
  decide +kernel
def t9666 : CertTree := (.advance 5 7 t24300)
theorem t9666_ok : checkTreeNode 11 72 7 [1,0,6,3,0,5,2,0,0,4] [] [] t9666 = true := by
  dsimp only [t9666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24300_ok]
  decide +kernel
def t9665 : CertTree := (.conflictDup 0 2 5 7)
theorem t9665_ok : checkTreeNode 11 72 7 [1,6,0,3,0,5,2,0,0,4] [] [] t9665 = true := by
  decide +kernel
def t9664 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t9664_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,2,0,0,4] [6] [] t9664 = true := by
  decide +kernel
def t9663 : CertTree := (.branch false t24295 [(1,t24296),(2,t24297),(5,t24298),(7,t24299)])
theorem t9663_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,2,0,6,4] [] [] t9663 = true := by
  dsimp only [t9663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24295_ok,t24296_ok,t24297_ok,t24298_ok,t24299_ok]
  decide +kernel
def t9662 : CertTree := (.conflictDup 3 5 6 8)
theorem t9662_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,2,6,0,4] [] [] t9662 = true := by
  decide +kernel
def t9661 : CertTree := (.conflictDup 3 5 5 7)
theorem t9661_ok : checkTreeNode 11 72 7 [1,0,0,3,5,6,2,0,0,4] [] [] t9661 = true := by
  decide +kernel
def t9660 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9660_ok : checkTreeNode 11 72 7 [1,0,6,3,5,0,2,0,0,4] [] [] t9660 = true := by
  decide +kernel
def t9659 : CertTree := (.advance 0 2 t24294)
theorem t9659_ok : checkTreeNode 11 72 7 [1,6,0,3,5,0,2,0,0,4] [] [] t9659 = true := by
  dsimp only [t9659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24294_ok]
  decide +kernel
def t9658 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t9658_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,2,0,0,4] [6] [] t9658 = true := by
  decide +kernel
def t9657 : CertTree := (.branch false t24289 [(1,t24290),(4,t24291),(5,t24292),(7,t24293)])
theorem t9657_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,2,0,6,4] [] [] t9657 = true := by
  dsimp only [t9657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24289_ok,t24290_ok,t24291_ok,t24292_ok,t24293_ok]
  decide +kernel
def t9656 : CertTree := (.conflictDup 2 4 6 8)
theorem t9656_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,2,6,0,4] [] [] t9656 = true := by
  decide +kernel
def t9655 : CertTree := (.conflictDup 2 4 5 7)
theorem t9655_ok : checkTreeNode 11 72 7 [1,0,5,3,0,6,2,0,0,4] [] [] t9655 = true := by
  decide +kernel
def t9654 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9654_ok : checkTreeNode 11 72 7 [1,0,5,3,6,0,2,0,0,4] [] [] t9654 = true := by
  decide +kernel
def t9653 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t9653_ok : checkTreeNode 11 72 7 [1,6,5,3,0,0,2,0,0,4] [] [] t9653 = true := by
  decide +kernel
def t9652 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9652_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,2,0,0,4] [6] [] t9652 = true := by
  decide +kernel
def t9651 : CertTree := (.branch false t24283 [(2,t24284),(4,t24285),(5,t24286),(7,t24287),(8,t24288)])
theorem t9651_ok : checkTreeNode 11 72 7 [1,5,0,3,0,0,2,0,0,4] [] [] t9651 = true := by
  dsimp only [t9651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24283_ok,t24284_ok,t24285_ok,t24286_ok,t24287_ok,t24288_ok]
  decide +kernel
def t2983 : CertTree := (.branch false t9670 [(1,t9671),(2,t9672),(4,t9673),(5,t9674),(8,t9675)])
theorem t2983_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,5,0,4] [] [] t2983 = true := by
  dsimp only [t2983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9670_ok,t9671_ok,t9672_ok,t9673_ok,t9674_ok,t9675_ok]
  decide +kernel
def t2982 : CertTree := (.branch false t9664 [(1,t9665),(2,t9666),(4,t9667),(7,t9668),(8,t9669)])
theorem t2982_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,2,0,0,4] [] [] t2982 = true := by
  dsimp only [t2982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9664_ok,t9665_ok,t9666_ok,t9667_ok,t9668_ok,t9669_ok]
  decide +kernel
def t2981 : CertTree := (.branch false t9658 [(1,t9659),(2,t9660),(5,t9661),(7,t9662),(8,t9663)])
theorem t2981_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,2,0,0,4] [] [] t2981 = true := by
  dsimp only [t2981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9658_ok,t9659_ok,t9660_ok,t9661_ok,t9662_ok,t9663_ok]
  decide +kernel
def t2980 : CertTree := (.branch false t9652 [(1,t9653),(4,t9654),(5,t9655),(7,t9656),(8,t9657)])
theorem t2980_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,2,0,0,4] [] [] t2980 = true := by
  dsimp only [t2980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9652_ok,t9653_ok,t9654_ok,t9655_ok,t9656_ok,t9657_ok]
  decide +kernel
def t2979 : CertTree := (.advance 0 2 t9651)
theorem t2979_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,2,0,0,4] [] [] t2979 = true := by
  dsimp only [t2979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9651_ok]
  decide +kernel
end Pure11L72
