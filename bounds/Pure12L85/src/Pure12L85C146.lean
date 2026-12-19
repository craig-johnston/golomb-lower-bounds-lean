import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157829 : CertTree := (.conflictDup 5 7 8 11)
theorem t157829_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,12,4,9,5,6] [] [] t157829 = true := by
  decide +kernel
def t157828 : CertTree := (.conflictDup 1 3 8 10)
theorem t157828_ok : checkTreeNode 12 85 13 [1,2,12,10,7,8,0,4,9,5,6] [] [] t157828 = true := by
  decide +kernel
def t157827 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157827_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,0,4,9,5,6] [12] [] t157827 = true := by
  decide +kernel
def t157826 : CertTree := (.conflictDup 3 6 6 9)
theorem t157826_ok : checkTreeNode 12 85 13 [1,2,0,8,7,10,12,4,9,5,6] [] [] t157826 = true := by
  decide +kernel
def t157825 : CertTree := (.conflictDup 2 4 8 11)
theorem t157825_ok : checkTreeNode 12 85 13 [1,2,12,8,7,10,0,4,9,5,6] [] [] t157825 = true := by
  decide +kernel
def t157824 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157824_ok : checkTreeNode 12 85 13 [1,2,0,8,7,10,0,4,9,5,6] [12] [] t157824 = true := by
  decide +kernel
def t117987 : CertTree := (.branch false t157827 [(2,t157828),(6,t157829)])
theorem t117987_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,0,4,9,5,6] [] [] t117987 = true := by
  dsimp only [t117987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157827_ok,t157828_ok,t157829_ok]
  decide +kernel
def t117986 : CertTree := (.branch false t157824 [(2,t157825),(6,t157826)])
theorem t117986_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,0,4,9,5,6] [] [] t117986 = true := by
  dsimp only [t117986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157824_ok,t157825_ok,t157826_ok]
  decide +kernel
def t80194 : CertTree := (.conflictDup 5 7 8 10)
theorem t80194_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,8,4,10,5,6] [] [] t80194 = true := by
  decide +kernel
def t80193 : CertTree := (.conflictDup 3 5 5 8)
theorem t80193_ok : checkTreeNode 12 85 11 [1,2,0,10,9,7,8,4,0,5,6] [] [] t80193 = true := by
  decide +kernel
def t80192 : CertTree := (.conflictDup 1 3 6 8)
theorem t80192_ok : checkTreeNode 12 85 11 [1,2,10,0,9,7,8,4,0,5,6] [] [] t80192 = true := by
  decide +kernel
def t80191 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80191_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,8,4,0,5,6] [10] [] t80191 = true := by
  decide +kernel
def t80190 : CertTree := (.conflictDup 5 7 8 10)
theorem t80190_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,8,4,10,5,6] [] [] t80190 = true := by
  decide +kernel
def t80189 : CertTree := (.conflictDup 3 5 5 8)
theorem t80189_ok : checkTreeNode 12 85 11 [1,2,0,9,10,7,8,4,0,5,6] [] [] t80189 = true := by
  decide +kernel
def t80188 : CertTree := (.conflictDup 1 3 6 8)
theorem t80188_ok : checkTreeNode 12 85 11 [1,2,10,9,0,7,8,4,0,5,6] [] [] t80188 = true := by
  decide +kernel
def t80187 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80187_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,8,4,0,5,6] [10] [] t80187 = true := by
  decide +kernel
def t80186 : CertTree := (.conflictDup 4 6 8 10)
theorem t80186_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,9,4,10,5,6] [] [] t80186 = true := by
  decide +kernel
def t80185 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80185_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,9,4,0,5,6] [] [] t80185 = true := by
  decide +kernel
def t80184 : CertTree := (.conflictDup 0 3 6 8)
theorem t80184_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,9,4,0,5,6] [] [] t80184 = true := by
  decide +kernel
def t80183 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80183_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,9,4,0,5,6] [10] [] t80183 = true := by
  decide +kernel
def t80182 : CertTree := (.conflictDup 4 6 8 10)
theorem t80182_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,4,10,5,6] [] [] t80182 = true := by
  decide +kernel
def t80181 : CertTree := (.conflictDup 3 5 5 7)
theorem t80181_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,10,4,0,5,6] [] [] t80181 = true := by
  decide +kernel
def t80180 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80180_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,0,4,0,5,6] [] [] t80180 = true := by
  decide +kernel
def t80179 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80179_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,4,0,5,6] [10] [] t80179 = true := by
  decide +kernel
def t80178 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80178_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,4,10,5,6] [] [] t80178 = true := by
  decide +kernel
def t80177 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80177_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,9,4,0,5,6] [] [] t80177 = true := by
  decide +kernel
def t80176 : CertTree := (.conflictDup 0 3 6 8)
theorem t80176_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,9,4,0,5,6] [] [] t80176 = true := by
  decide +kernel
def t80175 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80175_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,4,0,5,6] [10] [] t80175 = true := by
  decide +kernel
def t80174 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t80174_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,4,10,5,6] [] [] t80174 = true := by
  decide +kernel
def t80173 : CertTree := (.conflictDup 3 5 5 7)
theorem t80173_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,10,4,0,5,6] [] [] t80173 = true := by
  decide +kernel
def t80172 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80172_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,0,4,0,5,6] [] [] t80172 = true := by
  decide +kernel
def t80171 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80171_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,4,0,5,6] [10] [] t80171 = true := by
  decide +kernel
def t80170 : CertTree := (.conflictDup 5 8 8 11)
theorem t80170_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,4,10,5,6] [] [] t80170 = true := by
  decide +kernel
def t80169 : CertTree := (.conflictDup 3 5 5 7)
theorem t80169_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,8,4,0,5,6] [] [] t80169 = true := by
  decide +kernel
def t80168 : CertTree := (.conflictDup 1 3 6 8)
theorem t80168_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,8,4,0,5,6] [] [] t80168 = true := by
  decide +kernel
def t80167 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80167_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,4,0,5,6] [10] [] t80167 = true := by
  decide +kernel
def t80166 : CertTree := (.conflictDup 6 8 8 10)
theorem t80166_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,10,4,9,5,6] [] [] t80166 = true := by
  decide +kernel
def t80165 : CertTree := (.advance 9 11 t117987)
theorem t80165_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,0,4,9,5,6] [] [] t80165 = true := by
  dsimp only [t80165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117987_ok]
  decide +kernel
def t80164 : CertTree := (.conflictDup 0 3 7 9)
theorem t80164_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,0,4,9,5,6] [] [] t80164 = true := by
  decide +kernel
def t80163 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80163_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,0,4,9,5,6] [10] [] t80163 = true := by
  decide +kernel
def t80162 : CertTree := (.conflictDup 5 8 8 11)
theorem t80162_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,9,4,10,5,6] [] [] t80162 = true := by
  decide +kernel
def t80161 : CertTree := (.conflictDup 3 5 5 7)
theorem t80161_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,9,4,0,5,6] [] [] t80161 = true := by
  decide +kernel
def t80160 : CertTree := (.conflictDup 0 3 6 8)
theorem t80160_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,9,4,0,5,6] [] [] t80160 = true := by
  decide +kernel
def t80159 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80159_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,9,4,0,5,6] [10] [] t80159 = true := by
  decide +kernel
def t80158 : CertTree := (.conflictDup 4 6 8 10)
theorem t80158_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,4,10,5,6] [] [] t80158 = true := by
  decide +kernel
def t80157 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80157_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,10,4,0,5,6] [] [] t80157 = true := by
  decide +kernel
def t80156 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80156_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,0,4,0,5,6] [] [] t80156 = true := by
  decide +kernel
def t80155 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80155_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,4,0,5,6] [10] [] t80155 = true := by
  decide +kernel
def t80154 : CertTree := (.conflictDup 6 8 8 10)
theorem t80154_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,10,4,9,5,6] [] [] t80154 = true := by
  decide +kernel
def t80153 : CertTree := (.advance 9 11 t117986)
theorem t80153_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,0,4,9,5,6] [] [] t80153 = true := by
  dsimp only [t80153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117986_ok]
  decide +kernel
def t80152 : CertTree := (.conflictDup 1 4 8 11)
theorem t80152_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,0,4,9,5,6] [] [] t80152 = true := by
  decide +kernel
def t80151 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80151_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,4,9,5,6] [10] [] t80151 = true := by
  decide +kernel
def t80150 : CertTree := (.conflictDup 3 5 8 10)
theorem t80150_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,4,10,5,6] [] [] t80150 = true := by
  decide +kernel
def t80149 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80149_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,10,4,0,5,6] [] [] t80149 = true := by
  decide +kernel
def t80148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80148_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,0,4,0,5,6] [] [] t80148 = true := by
  decide +kernel
def t80147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80147_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,4,0,5,6] [10] [] t80147 = true := by
  decide +kernel
def t80146 : CertTree := (.conflictDup 5 8 8 11)
theorem t80146_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,4,10,5,6] [] [] t80146 = true := by
  decide +kernel
def t80145 : CertTree := (.conflictDup 3 5 5 7)
theorem t80145_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,8,4,0,5,6] [] [] t80145 = true := by
  decide +kernel
def t80144 : CertTree := (.conflictDup 1 3 6 8)
theorem t80144_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,8,4,0,5,6] [] [] t80144 = true := by
  decide +kernel
def t80143 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80143_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,4,0,5,6] [10] [] t80143 = true := by
  decide +kernel
def t80142 : CertTree := (.conflictDup 5 8 8 11)
theorem t80142_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,4,10,5,6] [] [] t80142 = true := by
  decide +kernel
def t80141 : CertTree := (.conflictDup 3 5 5 7)
theorem t80141_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,9,4,0,5,6] [] [] t80141 = true := by
  decide +kernel
def t80140 : CertTree := (.conflictDup 0 3 6 8)
theorem t80140_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,9,4,0,5,6] [] [] t80140 = true := by
  decide +kernel
def t80139 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80139_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,4,0,5,6] [10] [] t80139 = true := by
  decide +kernel
def t80138 : CertTree := (.dual 10002 [(833,p 0x54839839ca24418820c2),(834,p 0x2641cc24418820c2)] [])
theorem t80138_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,4,10,5,6] [] [] t80138 = true := by
  decide +kernel
def t80137 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80137_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,10,4,0,5,6] [] [] t80137 = true := by
  decide +kernel
def t80136 : CertTree := (.conflictDup 2 4 4 6)
theorem t80136_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,0,4,0,5,6] [] [] t80136 = true := by
  decide +kernel
def t80135 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80135_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,4,0,5,6] [10] [] t80135 = true := by
  decide +kernel
def t80134 : CertTree := (.conflictDup 3 5 8 10)
theorem t80134_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,4,10,5,6] [] [] t80134 = true := by
  decide +kernel
def t80133 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80133_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,10,4,0,5,6] [] [] t80133 = true := by
  decide +kernel
def t80132 : CertTree := (.conflictDup 2 4 4 6)
theorem t80132_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,0,4,0,5,6] [] [] t80132 = true := by
  decide +kernel
def t80131 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80131_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,4,0,5,6] [10] [] t80131 = true := by
  decide +kernel
def t44491 : CertTree := (.conflictDup 7 9 9 11)
theorem t44491_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,9,4,7,6] [] [] t44491 = true := by
  decide +kernel
def t44490 : CertTree := (.conflictDup 5 7 8 11)
theorem t44490_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,0,4,7,6] [] [] t44490 = true := by
  decide +kernel
def t44489 : CertTree := (.conflictDup 4 6 8 11)
theorem t44489_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,0,4,7,6] [] [] t44489 = true := by
  decide +kernel
def t44488 : CertTree := (.conflictDup 0 4 8 11)
theorem t44488_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,0,4,7,6] [] [] t44488 = true := by
  decide +kernel
def t44487 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44487_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,0,4,7,6] [9] [] t44487 = true := by
  decide +kernel
def t44351 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t44351_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,4,9,5,6] [] [] t44351 = true := by
  decide +kernel
def t44350 : CertTree := (.branch false t80191 [(2,t80192),(3,t80193),(8,t80194)])
theorem t44350_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,8,4,0,5,6] [] [] t44350 = true := by
  dsimp only [t44350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80191_ok,t80192_ok,t80193_ok,t80194_ok]
  decide +kernel
def t44349 : CertTree := (.branch false t80187 [(2,t80188),(4,t80189),(8,t80190)])
theorem t44349_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,8,4,0,5,6] [] [] t44349 = true := by
  dsimp only [t44349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80187_ok,t80188_ok,t80189_ok,t80190_ok]
  decide +kernel
def t44348 : CertTree := (.conflictDup 1 3 9 11)
theorem t44348_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,8,4,0,5,6] [] [] t44348 = true := by
  decide +kernel
def t44347 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t44347_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,4,0,5,6] [9] [] t44347 = true := by
  decide +kernel
def t44346 : CertTree := (.dual 6 [(1,p 0x1320e60e728d24418820c2)] [])
theorem t44346_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,4,9,5,6] [] [] t44346 = true := by
  decide +kernel
def t44345 : CertTree := (.branch false t80183 [(2,t80184),(3,t80185),(8,t80186)])
theorem t44345_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,9,4,0,5,6] [] [] t44345 = true := by
  dsimp only [t44345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80183_ok,t80184_ok,t80185_ok,t80186_ok]
  decide +kernel
def t44344 : CertTree := (.branch false t80179 [(2,t80180),(6,t80181),(8,t80182)])
theorem t44344_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,0,4,0,5,6] [] [] t44344 = true := by
  dsimp only [t44344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80179_ok,t80180_ok,t80181_ok,t80182_ok]
  decide +kernel
def t44343 : CertTree := (.conflictDup 1 3 9 11)
theorem t44343_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,0,4,0,5,6] [] [] t44343 = true := by
  decide +kernel
def t44342 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44342_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,4,0,5,6] [9] [] t44342 = true := by
  decide +kernel
def t44341 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44341_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,4,9,5,6] [] [] t44341 = true := by
  decide +kernel
def t44340 : CertTree := (.branch false t80175 [(2,t80176),(4,t80177),(8,t80178)])
theorem t44340_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,4,0,5,6] [] [] t44340 = true := by
  dsimp only [t44340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80175_ok,t80176_ok,t80177_ok,t80178_ok]
  decide +kernel
def t44339 : CertTree := (.branch false t80171 [(2,t80172),(6,t80173),(8,t80174)])
theorem t44339_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,4,0,5,6] [] [] t44339 = true := by
  dsimp only [t44339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80171_ok,t80172_ok,t80173_ok,t80174_ok]
  decide +kernel
def t44338 : CertTree := (.conflictDup 1 3 9 11)
theorem t44338_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,4,0,5,6] [] [] t44338 = true := by
  decide +kernel
def t44337 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44337_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,4,0,5,6] [9] [] t44337 = true := by
  decide +kernel
def t44336 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44336_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,4,9,5,6] [] [] t44336 = true := by
  decide +kernel
def t44335 : CertTree := (.branch false t80167 [(2,t80168),(3,t80169),(8,t80170)])
theorem t44335_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,8,4,0,5,6] [] [] t44335 = true := by
  dsimp only [t44335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80167_ok,t80168_ok,t80169_ok,t80170_ok]
  decide +kernel
def t44334 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44334_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,8,4,0,5,6] [] [] t44334 = true := by
  decide +kernel
def t44333 : CertTree := (.conflictDup 1 3 9 11)
theorem t44333_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,8,4,0,5,6] [] [] t44333 = true := by
  decide +kernel
def t44332 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44332_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,4,0,5,6] [9] [] t44332 = true := by
  decide +kernel
def t44331 : CertTree := (.branch false t80163 [(2,t80164),(3,t80165),(6,t80166)])
theorem t44331_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,4,9,5,6] [] [] t44331 = true := by
  dsimp only [t44331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80163_ok,t80164_ok,t80165_ok,t80166_ok]
  decide +kernel
def t44330 : CertTree := (.branch false t80159 [(2,t80160),(3,t80161),(8,t80162)])
theorem t44330_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,9,4,0,5,6] [] [] t44330 = true := by
  dsimp only [t44330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80159_ok,t80160_ok,t80161_ok,t80162_ok]
  decide +kernel
def t44329 : CertTree := (.branch false t80155 [(2,t80156),(6,t80157),(8,t80158)])
theorem t44329_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,0,4,0,5,6] [] [] t44329 = true := by
  dsimp only [t44329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80155_ok,t80156_ok,t80157_ok,t80158_ok]
  decide +kernel
def t44328 : CertTree := (.conflictDup 1 3 9 11)
theorem t44328_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,0,4,0,5,6] [] [] t44328 = true := by
  decide +kernel
def t44327 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44327_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,4,0,5,6] [9] [] t44327 = true := by
  decide +kernel
def t44326 : CertTree := (.branch false t80151 [(2,t80152),(5,t80153),(6,t80154)])
theorem t44326_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,4,9,5,6] [] [] t44326 = true := by
  dsimp only [t44326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80151_ok,t80152_ok,t80153_ok,t80154_ok]
  decide +kernel
def t44325 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44325_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,9,4,0,5,6] [] [] t44325 = true := by
  decide +kernel
def t44324 : CertTree := (.branch false t80147 [(2,t80148),(6,t80149),(8,t80150)])
theorem t44324_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,0,4,0,5,6] [] [] t44324 = true := by
  dsimp only [t44324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80147_ok,t80148_ok,t80149_ok,t80150_ok]
  decide +kernel
def t44323 : CertTree := (.conflictDup 1 3 9 11)
theorem t44323_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,0,4,0,5,6] [] [] t44323 = true := by
  decide +kernel
def t44322 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44322_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,4,0,5,6] [9] [] t44322 = true := by
  decide +kernel
def t44321 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44321_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,4,9,5,6] [] [] t44321 = true := by
  decide +kernel
def t44320 : CertTree := (.branch false t80143 [(2,t80144),(4,t80145),(8,t80146)])
theorem t44320_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,8,4,0,5,6] [] [] t44320 = true := by
  dsimp only [t44320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80143_ok,t80144_ok,t80145_ok,t80146_ok]
  decide +kernel
def t44319 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44319_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,8,4,0,5,6] [] [] t44319 = true := by
  decide +kernel
def t44318 : CertTree := (.conflictDup 1 3 9 11)
theorem t44318_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,8,4,0,5,6] [] [] t44318 = true := by
  decide +kernel
def t44317 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44317_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,4,0,5,6] [9] [] t44317 = true := by
  decide +kernel
def t44316 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44316_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,4,9,5,6] [] [] t44316 = true := by
  decide +kernel
def t44315 : CertTree := (.branch false t80139 [(2,t80140),(4,t80141),(8,t80142)])
theorem t44315_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,4,0,5,6] [] [] t44315 = true := by
  dsimp only [t44315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80139_ok,t80140_ok,t80141_ok,t80142_ok]
  decide +kernel
def t44314 : CertTree := (.branch false t80135 [(2,t80136),(6,t80137),(8,t80138)])
theorem t44314_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,4,0,5,6] [] [] t44314 = true := by
  dsimp only [t44314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80135_ok,t80136_ok,t80137_ok,t80138_ok]
  decide +kernel
def t44313 : CertTree := (.conflictDup 1 3 9 11)
theorem t44313_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,4,0,5,6] [] [] t44313 = true := by
  decide +kernel
def t44312 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44312_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,4,0,5,6] [9] [] t44312 = true := by
  decide +kernel
def t44311 : CertTree := (.dual 13 [(1,p 0x1544731431882c418820c2),(1,p 0x13447314318824418820c2)] [])
theorem t44311_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,4,9,5,6] [] [] t44311 = true := by
  decide +kernel
def t44310 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44310_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,9,4,0,5,6] [] [] t44310 = true := by
  decide +kernel
def t44309 : CertTree := (.branch false t80131 [(2,t80132),(6,t80133),(8,t80134)])
theorem t44309_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,0,4,0,5,6] [] [] t44309 = true := by
  dsimp only [t44309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80131_ok,t80132_ok,t80133_ok,t80134_ok]
  decide +kernel
def t44308 : CertTree := (.conflictDup 1 3 9 11)
theorem t44308_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,0,4,0,5,6] [] [] t44308 = true := by
  decide +kernel
def t44307 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44307_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,4,0,5,6] [9] [] t44307 = true := by
  decide +kernel
def t44306 : CertTree := (.conflictDup 4 6 8 10)
theorem t44306_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,4,9,5,7] [] [] t44306 = true := by
  decide +kernel
def t44305 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t44305_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,4,0,5,7] [] [] t44305 = true := by
  decide +kernel
def t44304 : CertTree := (.dual 10003 [(417,p 0x5cb4a0b94730939441c834618830c2),(833,p 0x2e5a5044839839ca24418820c2)] [])
theorem t44304_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,4,0,5,7] [] [] t44304 = true := by
  decide +kernel
def t44303 : CertTree := (.conflictDup 0 3 9 11)
theorem t44303_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,4,0,5,7] [] [] t44303 = true := by
  decide +kernel
def t44302 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44302_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,4,0,5,7] [9] [] t44302 = true := by
  decide +kernel
def t22514 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22514_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,8,4,7,6] [] [] t22514 = true := by
  decide +kernel
def t22513 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t22513_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,0,4,7,6] [] [] t22513 = true := by
  decide +kernel
def t22512 : CertTree := (.branch false t44487 [(2,t44488),(4,t44489),(6,t44490),(7,t44491)])
theorem t22512_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,0,4,7,6] [] [] t22512 = true := by
  dsimp only [t22512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44487_ok,t44488_ok,t44489_ok,t44490_ok,t44491_ok]
  decide +kernel
def t22511 : CertTree := (.conflictDup 3 5 9 11)
theorem t22511_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,0,4,7,6] [] [] t22511 = true := by
  decide +kernel
def t22510 : CertTree := (.conflictDup 2 4 9 11)
theorem t22510_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,0,4,7,6] [] [] t22510 = true := by
  decide +kernel
def t22509 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t22509_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,0,4,7,6] [8] [] t22509 = true := by
  decide +kernel
def t22424 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22424_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,4,8,5,6] [] [] t22424 = true := by
  decide +kernel
def t22423 : CertTree := (.branch false t44347 [(2,t44348),(3,t44349),(4,t44350),(8,t44351)])
theorem t22423_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,4,0,5,6] [] [] t22423 = true := by
  dsimp only [t22423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44347_ok,t44348_ok,t44349_ok,t44350_ok,t44351_ok]
  decide +kernel
def t22422 : CertTree := (.branch false t44342 [(2,t44343),(3,t44344),(6,t44345),(8,t44346)])
theorem t22422_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,4,0,5,6] [] [] t22422 = true := by
  dsimp only [t22422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44342_ok,t44343_ok,t44344_ok,t44345_ok,t44346_ok]
  decide +kernel
def t22421 : CertTree := (.branch false t44337 [(2,t44338),(4,t44339),(6,t44340),(8,t44341)])
theorem t22421_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,4,0,5,6] [] [] t22421 = true := by
  dsimp only [t22421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44337_ok,t44338_ok,t44339_ok,t44340_ok,t44341_ok]
  decide +kernel
def t22420 : CertTree := (.conflictDup 0 3 9 11)
theorem t22420_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,4,0,5,6] [] [] t22420 = true := by
  decide +kernel
def t22419 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22419_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,4,0,5,6] [8] [] t22419 = true := by
  decide +kernel
def t22418 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t22418_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,4,8,5,6] [] [] t22418 = true := by
  decide +kernel
def t22417 : CertTree := (.branch false t44332 [(2,t44333),(3,t44334),(5,t44335),(8,t44336)])
theorem t22417_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,4,0,5,6] [] [] t22417 = true := by
  dsimp only [t22417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44332_ok,t44333_ok,t44334_ok,t44335_ok,t44336_ok]
  decide +kernel
def t22416 : CertTree := (.branch false t44327 [(2,t44328),(3,t44329),(6,t44330),(8,t44331)])
theorem t22416_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,4,0,5,6] [] [] t22416 = true := by
  dsimp only [t22416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44327_ok,t44328_ok,t44329_ok,t44330_ok,t44331_ok]
  decide +kernel
def t22415 : CertTree := (.branch false t44322 [(2,t44323),(5,t44324),(6,t44325),(8,t44326)])
theorem t22415_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,4,0,5,6] [] [] t22415 = true := by
  dsimp only [t22415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44322_ok,t44323_ok,t44324_ok,t44325_ok,t44326_ok]
  decide +kernel
def t22414 : CertTree := (.conflictDup 0 3 9 11)
theorem t22414_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,4,0,5,6] [] [] t22414 = true := by
  decide +kernel
def t22413 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22413_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,4,0,5,6] [8] [] t22413 = true := by
  decide +kernel
def t22412 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22412_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,4,8,5,6] [] [] t22412 = true := by
  decide +kernel
def t22411 : CertTree := (.branch false t44317 [(2,t44318),(4,t44319),(5,t44320),(8,t44321)])
theorem t22411_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,4,0,5,6] [] [] t22411 = true := by
  dsimp only [t22411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44317_ok,t44318_ok,t44319_ok,t44320_ok,t44321_ok]
  decide +kernel
def t22410 : CertTree := (.branch false t44312 [(2,t44313),(4,t44314),(6,t44315),(8,t44316)])
theorem t22410_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,4,0,5,6] [] [] t22410 = true := by
  dsimp only [t22410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44312_ok,t44313_ok,t44314_ok,t44315_ok,t44316_ok]
  decide +kernel
def t22409 : CertTree := (.branch false t44307 [(2,t44308),(5,t44309),(6,t44310),(8,t44311)])
theorem t22409_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,4,0,5,6] [] [] t22409 = true := by
  dsimp only [t22409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44307_ok,t44308_ok,t44309_ok,t44310_ok,t44311_ok]
  decide +kernel
def t22408 : CertTree := (.conflictDup 0 3 9 11)
theorem t22408_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,4,0,5,6] [] [] t22408 = true := by
  decide +kernel
def t22407 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t22407_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,4,0,5,6] [8] [] t22407 = true := by
  decide +kernel
def t22406 : CertTree := (.conflictDup 7 9 9 11)
theorem t22406_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,4,8,5,7] [] [] t22406 = true := by
  decide +kernel
def t22405 : CertTree := (.conflictDup 6 8 9 11)
theorem t22405_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,4,0,5,7] [] [] t22405 = true := by
  decide +kernel
def t22404 : CertTree := (.branch false t44302 [(2,t44303),(3,t44304),(6,t44305),(8,t44306)])
theorem t22404_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,4,0,5,7] [] [] t22404 = true := by
  dsimp only [t22404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44302_ok,t44303_ok,t44304_ok,t44305_ok,t44306_ok]
  decide +kernel
def t22403 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t22403_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,4,0,5,7] [] [] t22403 = true := by
  decide +kernel
def t22402 : CertTree := (.dual 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0xa9294111ce61a2108),(714,p 0x4a521ce71a2108)] [])
theorem t22402_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,4,0,5,7] [] [] t22402 = true := by
  decide +kernel
def t22401 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22401_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,4,0,5,7] [8] [] t22401 = true := by
  decide +kernel
def t10888 : CertTree := (.branch false t22509 [(2,t22510),(4,t22511),(5,t22512),(6,t22513),(7,t22514)])
theorem t10888_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,4,7,6] [] [] t10888 = true := by
  dsimp only [t10888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22509_ok,t22510_ok,t22511_ok,t22512_ok,t22513_ok,t22514_ok]
  decide +kernel
def t10887 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t10887_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,7,4,0,6] [] [] t10887 = true := by
  decide +kernel
def t10886 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t10886_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,7,0,4,0,6] [] [] t10886 = true := by
  decide +kernel
def t10885 : CertTree := (.dual 9 [(1,p 0x2e5a925d524e61e39482c518828c2)] [])
theorem t10885_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,0,0,4,0,6] [] [] t10885 = true := by
  decide +kernel
def t10884 : CertTree := (.dual 4999 [(345,p 0x2e5a925d74c8314398834518828c2),(172,p 0x2e5a925d344731439882c518828c2),(345,p 0xa528318c)] [])
theorem t10884_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,0,0,4,0,6] [] [] t10884 = true := by
  decide +kernel
def t10883 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t10883_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,0,0,4,0,6] [] [] t10883 = true := by
  decide +kernel
def t10882 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t10882_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,4,0,6] [7] [] t10882 = true := by
  decide +kernel
def t10846 : CertTree := (.conflictDup 7 9 9 11)
theorem t10846_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,4,7,5,6] [] [] t10846 = true := by
  decide +kernel
def t10845 : CertTree := (.conflictDup 6 8 9 11)
theorem t10845_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,4,0,5,6] [] [] t10845 = true := by
  decide +kernel
def t10844 : CertTree := (.branch false t22419 [(2,t22420),(3,t22421),(4,t22422),(6,t22423),(8,t22424)])
theorem t10844_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,4,0,5,6] [] [] t10844 = true := by
  dsimp only [t10844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22419_ok,t22420_ok,t22421_ok,t22422_ok,t22423_ok,t22424_ok]
  decide +kernel
def t10843 : CertTree := (.branch false t22413 [(2,t22414),(3,t22415),(5,t22416),(6,t22417),(8,t22418)])
theorem t10843_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,4,0,5,6] [] [] t10843 = true := by
  dsimp only [t10843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22413_ok,t22414_ok,t22415_ok,t22416_ok,t22417_ok,t22418_ok]
  decide +kernel
def t10842 : CertTree := (.branch false t22407 [(2,t22408),(4,t22409),(5,t22410),(6,t22411),(8,t22412)])
theorem t10842_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,4,0,5,6] [] [] t10842 = true := by
  dsimp only [t10842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22407_ok,t22408_ok,t22409_ok,t22410_ok,t22411_ok,t22412_ok]
  decide +kernel
def t10841 : CertTree := (.dual 10 [(1,p 0x172d282689e68a41842082102),(1,p 0x152528226962108),(2,p 0x1e6962108)] [])
theorem t10841_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,4,0,5,6] [] [] t10841 = true := by
  decide +kernel
def t10840 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t10840_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,4,0,5,6] [7] [] t10840 = true := by
  decide +kernel
def t10839 : CertTree := (.branch false t22401 [(2,t22402),(3,t22403),(4,t22404),(6,t22405),(8,t22406)])
theorem t10839_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,4,0,5,7] [] [] t10839 = true := by
  dsimp only [t10839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22401_ok,t22402_ok,t22403_ok,t22404_ok,t22405_ok,t22406_ok]
  decide +kernel
def t10838 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10838_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,4,7,5,0] [] [] t10838 = true := by
  decide +kernel
def t10837 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t10837_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,4,0,5,0] [] [] t10837 = true := by
  decide +kernel
def t10836 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e610728d2c518820c2),(454,p 0x5cb5a8b96941320e610728d2c518820c2),(455,p 0x5cb5a8b96941320e610728d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t10836_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,4,0,5,0] [] [] t10836 = true := by
  decide +kernel
def t10835 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t10835_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,4,0,5,0] [] [] t10835 = true := by
  decide +kernel
def t10834 : CertTree := (.dual 10000 [(1538,p 0x5cb5a8b94941120e61e68841842082102),(770,p 0x5cb5a8a9294111ce61a2108),(769,p 0xb5ac294a)] [])
theorem t10834_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,4,0,5,0] [] [] t10834 = true := by
  decide +kernel
def t10833 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10833_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,4,0,5,0] [7] [] t10833 = true := by
  decide +kernel
def t4451 : CertTree := (.branch false t10882 [(2,t10883),(4,t10884),(5,t10885),(6,t10886),(7,t10887),(9,t10888)])
theorem t4451_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,4,0,6] [] [] t4451 = true := by
  dsimp only [t4451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10882_ok,t10883_ok,t10884_ok,t10885_ok,t10886_ok,t10887_ok,t10888_ok]
  decide +kernel
def t4450 : CertTree := (.dual 8 [(1,p 0xb96b50b5a4baa89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t4450_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,4,6,0] [] [] t4450 = true := by
  decide +kernel
def t4449 : CertTree := (.dual 10000 [(833,p 0xbae5a922d482a8a231482c518828c2),(417,p 0xbae5a922d482a8a2314824418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4449_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,6,4,0,0] [] [] t4449 = true := by
  decide +kernel
def t4448 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4448_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,6,0,4,0,0] [] [] t4448 = true := by
  decide +kernel
def t4447 : CertTree := (.dual 9997 [(169,p 0xbae5a925d728e626414834618830c2),(113,p 0xbae5a925d524e61e394834618830c2),(509,p 0xbae5a925d320e61e39482c418820c2),(508,p 0xbae5a9255320e61e314824418820c2),(2091,p 0x2e5294)] [])
theorem t4447_ok : checkTreeNode 12 85 7 [1,2,0,5,0,6,0,0,4,0,0] [] [] t4447 = true := by
  decide +kernel
def t4446 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4446_ok : checkTreeNode 12 85 7 [1,2,0,5,6,0,0,0,4,0,0] [] [] t4446 = true := by
  decide +kernel
def t4445 : CertTree := (.dual 48 [(2,p 0xbae5a925d74d11ca40c51852882942),(1,p 0x2eb96a4974d13c62902946),(2,p 0x175cb524ba289e3148),(3,p 0x175cb5248a279a2948),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t4445_ok : checkTreeNode 12 85 7 [1,2,6,5,0,0,0,0,4,0,0] [] [] t4445 = true := by
  decide +kernel
def t4444 : CertTree := (.dual 48 [(2,p 0x175cb524bae9a2394834518828c2),(1,p 0x175cb524ba689e31482c418820c2),(2,p 0x175cb524ba289e314824418820c2),(3,p 0x175cb5248a279a29481c318818c2),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t4444_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,4,0,0] [6] [] t4444 = true := by
  decide +kernel
def t4435 : CertTree := (.branch false t10840 [(2,t10841),(3,t10842),(4,t10843),(5,t10844),(6,t10845),(8,t10846)])
theorem t4435_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,4,0,5,6] [] [] t4435 = true := by
  dsimp only [t4435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10840_ok,t10841_ok,t10842_ok,t10843_ok,t10844_ok,t10845_ok,t10846_ok]
  decide +kernel
def t4434 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t4434_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,4,6,5,0] [] [] t4434 = true := by
  decide +kernel
def t4433 : CertTree := (.dual 10000 [(263,p 0xb96b5172d2816939544f34518828c2),(263,p 0xb96b5172d2816939344f34518828c2),(263,p 0xb96b5172d2816939344f2c518828c2),(264,p 0xb96b51729281293913cb24418820c2),(263,p 0x172d6a1294912c91c318818c2)] [])
theorem t4433_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,4,0,5,0] [] [] t4433 = true := by
  decide +kernel
def t4432 : CertTree := (.branch false t10833 [(2,t10834),(3,t10835),(4,t10836),(6,t10837),(8,t10838),(10,t10839)])
theorem t4432_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,4,0,5,0] [] [] t4432 = true := by
  dsimp only [t4432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10833_ok,t10834_ok,t10835_ok,t10836_ok,t10837_ok,t10838_ok,t10839_ok]
  decide +kernel
def t4431 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a890628d2c518828c2),(417,p 0xb96b5172d282a890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t4431_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,4,0,5,0] [] [] t4431 = true := by
  decide +kernel
def t4430 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a8a231482c518828c2),(417,p 0xb96b5172d282a8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t4430_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,4,0,5,0] [] [] t4430 = true := by
  decide +kernel
def t4429 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a268a41852082102),(454,p 0xb96b5172d28268a268a41852082102),(455,p 0xb96b5172d28268a268841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t4429_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,4,0,5,0] [] [] t4429 = true := by
  decide +kernel
def t4428 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t4428_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,4,0,5,0] [6] [] t4428 = true := by
  decide +kernel
def t1549 : CertTree := (.branch false t4444 [(2,t4445),(4,t4446),(5,t4447),(6,t4448),(7,t4449),(9,t4450),(10,t4451)])
theorem t1549_ok : checkTreeNode 12 85 6 [1,2,0,5,0,0,0,0,4,0,0] [] [] t1549 = true := by
  dsimp only [t1549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4444_ok,t4445_ok,t4446_ok,t4447_ok,t4448_ok,t4449_ok,t4450_ok,t4451_ok]
  decide +kernel
def t1548 : CertTree := (.dual 40 [(2,p 0x175cb524ba689e68a41852082902),(1,p 0x175cb524ba689e68a41842082102),(3,p 0x175cb5249a289e58841842082102),(1,p 0x172d4a2689e314a),(4,p 0x172d4a2279a294a)] [])
theorem t1548_ok : checkTreeNode 12 85 6 [1,2,5,0,0,0,0,0,4,0,0] [] [] t1548 = true := by
  decide +kernel
def t1547 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d344f34518828c2),(1,p 0x2eb96a4974d13cd2c418820c2),(2,p 0x2eb96a4974513cd24418820c2),(3,p 0x2eb96a49144f34b1c318818c2),(1,p 0x5cb52889e6962108),(15,p 0x5ad6)] [])
theorem t1547_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,4,0,0] [5] [] t1547 = true := by
  decide +kernel
def t1545 : CertTree := (.branch false t4428 [(2,t4429),(3,t4430),(4,t4431),(5,t4432),(6,t4433),(8,t4434),(10,t4435)])
theorem t1545_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,4,0,5,0] [] [] t1545 = true := by
  dsimp only [t1545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4428_ok,t4429_ok,t4430_ok,t4431_ok,t4432_ok,t4433_ok,t4434_ok,t4435_ok]
  decide +kernel
end Pure12L85
