import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210889 : CertTree := (.conflictDup 1 4 7 11)
theorem t210889_ok : checkTreeNode 12 85 17 [2,8,16,1,14,6,11,13,5,4,3] [] [] t210889 = true := by
  decide +kernel
def t210888 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210888_ok : checkTreeNode 12 85 17 [2,8,0,1,14,6,11,13,5,4,3] [16] [] t210888 = true := by
  decide +kernel
def t210150 : CertTree := (.branch false t210888 [(2,t210889)])
theorem t210150_ok : checkTreeNode 12 85 16 [2,8,0,1,14,6,11,13,5,4,3] [] [] t210150 = true := by
  dsimp only [t210150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210888_ok,t210889_ok]
  decide +kernel
def t207775 : CertTree := (.advance 3 5 t210150)
theorem t207775_ok : checkTreeNode 12 85 15 [2,8,0,1,14,6,11,13,5,4,3] [] [] t207775 = true := by
  dsimp only [t207775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210150_ok]
  decide +kernel
def t207774 : CertTree := (.conflictDup 0 4 7 11)
theorem t207774_ok : checkTreeNode 12 85 15 [2,8,14,1,0,6,11,13,5,4,3] [] [] t207774 = true := by
  decide +kernel
def t207773 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t207773_ok : checkTreeNode 12 85 15 [2,8,0,1,0,6,11,13,5,4,3] [14] [] t207773 = true := by
  decide +kernel
def t207772 : CertTree := (.conflictDup 3 7 7 10)
theorem t207772_ok : checkTreeNode 12 85 15 [2,6,0,1,11,10,5,14,9,4,3] [] [] t207772 = true := by
  decide +kernel
def t207771 : CertTree := (.conflictDup 2 4 5 7)
theorem t207771_ok : checkTreeNode 12 85 15 [2,6,14,1,11,10,5,0,9,4,3] [] [] t207771 = true := by
  decide +kernel
def t207770 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207770_ok : checkTreeNode 12 85 15 [2,6,0,1,11,10,5,0,9,4,3] [14] [] t207770 = true := by
  decide +kernel
def t207769 : CertTree := (.conflictDup 4 7 7 10)
theorem t207769_ok : checkTreeNode 12 85 15 [2,6,0,1,10,12,5,14,9,4,3] [] [] t207769 = true := by
  decide +kernel
def t207768 : CertTree := (.conflictDup 0 3 4 6)
theorem t207768_ok : checkTreeNode 12 85 15 [2,6,14,1,10,12,5,0,9,4,3] [] [] t207768 = true := by
  decide +kernel
def t207767 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207767_ok : checkTreeNode 12 85 15 [2,6,0,1,10,12,5,0,9,4,3] [14] [] t207767 = true := by
  decide +kernel
def t201045 : CertTree := (.branch false t207773 [(2,t207774),(4,t207775)])
theorem t201045_ok : checkTreeNode 12 85 14 [2,8,0,1,0,6,11,13,5,4,3] [] [] t201045 = true := by
  dsimp only [t201045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207773_ok,t207774_ok,t207775_ok]
  decide +kernel
def t201044 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t201044_ok : checkTreeNode 12 85 14 [2,8,0,1,13,6,11,0,5,4,3] [] [] t201044 = true := by
  decide +kernel
def t201043 : CertTree := (.dual 10001 [(1667,p 0x1721071a3148),(1666,p 0x2108162948)] [])
theorem t201043_ok : checkTreeNode 12 85 14 [2,8,13,1,0,6,11,0,5,4,3] [] [] t201043 = true := by
  decide +kernel
def t201042 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t201042_ok : checkTreeNode 12 85 14 [2,8,0,1,0,6,11,0,5,4,3] [13] [] t201042 = true := by
  decide +kernel
def t201041 : CertTree := (.conflictDup 5 7 7 11)
theorem t201041_ok : checkTreeNode 12 85 14 [2,6,0,1,11,9,13,5,10,4,3] [] [] t201041 = true := by
  decide +kernel
def t201040 : CertTree := (.conflictDup 2 4 8 10)
theorem t201040_ok : checkTreeNode 12 85 14 [2,6,13,1,11,9,0,5,10,4,3] [] [] t201040 = true := by
  decide +kernel
def t201039 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201039_ok : checkTreeNode 12 85 14 [2,6,0,1,11,9,0,5,10,4,3] [13] [] t201039 = true := by
  decide +kernel
def t201038 : CertTree := (.branch false t207770 [(2,t207771),(7,t207772)])
theorem t201038_ok : checkTreeNode 12 85 14 [2,6,0,1,11,10,5,0,9,4,3] [] [] t201038 = true := by
  dsimp only [t201038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207770_ok,t207771_ok,t207772_ok]
  decide +kernel
def t201037 : CertTree := (.branch false t207767 [(2,t207768),(7,t207769)])
theorem t201037_ok : checkTreeNode 12 85 14 [2,6,0,1,10,12,5,0,9,4,3] [] [] t201037 = true := by
  dsimp only [t201037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207767_ok,t207768_ok,t207769_ok]
  decide +kernel
def t201036 : CertTree := (.conflictDup 6 8 8 11)
theorem t201036_ok : checkTreeNode 12 85 14 [2,6,0,1,9,12,5,13,11,4,3] [] [] t201036 = true := by
  decide +kernel
def t201035 : CertTree := (.conflictDup 0 3 4 6)
theorem t201035_ok : checkTreeNode 12 85 14 [2,6,13,1,9,12,5,0,11,4,3] [] [] t201035 = true := by
  decide +kernel
def t201034 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201034_ok : checkTreeNode 12 85 14 [2,6,0,1,9,12,5,0,11,4,3] [13] [] t201034 = true := by
  decide +kernel
def t185198 : CertTree := (.branch false t201042 [(2,t201043),(4,t201044),(7,t201045)])
theorem t185198_ok : checkTreeNode 12 85 13 [2,8,0,1,0,6,11,0,5,4,3] [] [] t185198 = true := by
  dsimp only [t185198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201042_ok,t201043_ok,t201044_ok,t201045_ok]
  decide +kernel
def t185197 : CertTree := (.branch false t201039 [(2,t201040),(6,t201041)])
theorem t185197_ok : checkTreeNode 12 85 13 [2,6,0,1,11,9,0,5,10,4,3] [] [] t185197 = true := by
  dsimp only [t185197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201039_ok,t201040_ok,t201041_ok]
  decide +kernel
def t185196 : CertTree := (.conflictDup 4 6 8 11)
theorem t185196_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,0,5,12,4,3] [] [] t185196 = true := by
  decide +kernel
def t185195 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185195_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,12,5,0,4,3] [] [] t185195 = true := by
  decide +kernel
def t185194 : CertTree := (.conflictDup 1 4 4 6)
theorem t185194_ok : checkTreeNode 12 85 13 [2,6,12,1,10,9,0,5,0,4,3] [] [] t185194 = true := by
  decide +kernel
def t185193 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185193_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,0,5,0,4,3] [12] [] t185193 = true := by
  decide +kernel
def t185192 : CertTree := (.conflictDup 3 6 7 10)
theorem t185192_ok : checkTreeNode 12 85 13 [2,6,0,1,9,11,0,5,12,4,3] [] [] t185192 = true := by
  decide +kernel
def t185191 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185191_ok : checkTreeNode 12 85 13 [2,6,0,1,9,11,12,5,0,4,3] [] [] t185191 = true := by
  decide +kernel
def t185190 : CertTree := (.conflictDup 0 3 4 6)
theorem t185190_ok : checkTreeNode 12 85 13 [2,6,12,1,9,11,0,5,0,4,3] [] [] t185190 = true := by
  decide +kernel
def t185189 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185189_ok : checkTreeNode 12 85 13 [2,6,0,1,9,11,0,5,0,4,3] [12] [] t185189 = true := by
  decide +kernel
def t185188 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t185188_ok : checkTreeNode 12 85 13 [2,8,0,1,0,6,5,12,9,4,3] [] [] t185188 = true := by
  decide +kernel
def t185187 : CertTree := (.conflictDup 3 5 8 10)
theorem t185187_ok : checkTreeNode 12 85 13 [2,8,0,1,12,6,5,0,9,4,3] [] [] t185187 = true := by
  decide +kernel
def t185186 : CertTree := (.conflictDup 2 4 8 10)
theorem t185186_ok : checkTreeNode 12 85 13 [2,8,12,1,0,6,5,0,9,4,3] [] [] t185186 = true := by
  decide +kernel
def t185185 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185185_ok : checkTreeNode 12 85 13 [2,8,0,1,0,6,5,0,9,4,3] [12] [] t185185 = true := by
  decide +kernel
def t185184 : CertTree := (.advance 8 10 t201038)
theorem t185184_ok : checkTreeNode 12 85 13 [2,6,0,1,11,10,5,0,9,4,3] [] [] t185184 = true := by
  dsimp only [t185184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201038_ok]
  decide +kernel
def t185183 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t185183_ok : checkTreeNode 12 85 13 [2,6,0,1,10,0,5,12,9,4,3] [] [] t185183 = true := by
  decide +kernel
def t185182 : CertTree := (.advance 8 10 t201037)
theorem t185182_ok : checkTreeNode 12 85 13 [2,6,0,1,10,12,5,0,9,4,3] [] [] t185182 = true := by
  dsimp only [t185182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201037_ok]
  decide +kernel
def t185181 : CertTree := (.conflictDup 2 4 8 10)
theorem t185181_ok : checkTreeNode 12 85 13 [2,6,12,1,10,0,5,0,9,4,3] [] [] t185181 = true := by
  decide +kernel
def t185180 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185180_ok : checkTreeNode 12 85 13 [2,6,0,1,10,0,5,0,9,4,3] [12] [] t185180 = true := by
  decide +kernel
def t185179 : CertTree := (.conflictDup 4 6 8 11)
theorem t185179_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,5,0,12,4,3] [] [] t185179 = true := by
  decide +kernel
def t185178 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185178_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,5,12,0,4,3] [] [] t185178 = true := by
  decide +kernel
def t185177 : CertTree := (.conflictDup 1 4 4 6)
theorem t185177_ok : checkTreeNode 12 85 13 [2,6,12,1,10,9,5,0,0,4,3] [] [] t185177 = true := by
  decide +kernel
def t185176 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185176_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,5,0,0,4,3] [12] [] t185176 = true := by
  decide +kernel
def t185175 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185175_ok : checkTreeNode 12 85 13 [2,6,0,1,9,0,5,12,11,4,3] [] [] t185175 = true := by
  decide +kernel
def t185174 : CertTree := (.branch false t201034 [(2,t201035),(7,t201036)])
theorem t185174_ok : checkTreeNode 12 85 13 [2,6,0,1,9,12,5,0,11,4,3] [] [] t185174 = true := by
  dsimp only [t185174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201034_ok,t201035_ok,t201036_ok]
  decide +kernel
def t185173 : CertTree := (.conflictDup 1 3 8 11)
theorem t185173_ok : checkTreeNode 12 85 13 [2,6,12,1,9,0,5,0,11,4,3] [] [] t185173 = true := by
  decide +kernel
def t185172 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185172_ok : checkTreeNode 12 85 13 [2,6,0,1,9,0,5,0,11,4,3] [12] [] t185172 = true := by
  decide +kernel
def t185171 : CertTree := (.conflictDup 5 7 8 10)
theorem t185171_ok : checkTreeNode 12 85 13 [2,6,0,1,9,11,5,0,12,4,3] [] [] t185171 = true := by
  decide +kernel
def t185170 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185170_ok : checkTreeNode 12 85 13 [2,6,0,1,9,11,5,12,0,4,3] [] [] t185170 = true := by
  decide +kernel
def t185169 : CertTree := (.conflictDup 0 3 4 6)
theorem t185169_ok : checkTreeNode 12 85 13 [2,6,12,1,9,11,5,0,0,4,3] [] [] t185169 = true := by
  decide +kernel
def t185168 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185168_ok : checkTreeNode 12 85 13 [2,6,0,1,9,11,5,0,0,4,3] [12] [] t185168 = true := by
  decide +kernel
def t156292 : CertTree := (.dual 4 [(1,p 0x88e730d18a41220c4)] [])
theorem t156292_ok : checkTreeNode 12 85 12 [2,8,0,1,0,6,0,11,5,4,3] [] [] t156292 = true := by
  decide +kernel
def t156291 : CertTree := (.advance 8 11 t185198)
theorem t156291_ok : checkTreeNode 12 85 12 [2,8,0,1,0,6,11,0,5,4,3] [] [] t156291 = true := by
  dsimp only [t156291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185198_ok]
  decide +kernel
def t156290 : CertTree := (.conflictDup 3 5 8 11)
theorem t156290_ok : checkTreeNode 12 85 12 [2,8,0,1,11,6,0,0,5,4,3] [] [] t156290 = true := by
  decide +kernel
def t156289 : CertTree := (.conflictDup 2 4 8 11)
theorem t156289_ok : checkTreeNode 12 85 12 [2,8,11,1,0,6,0,0,5,4,3] [] [] t156289 = true := by
  decide +kernel
def t156288 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t156288_ok : checkTreeNode 12 85 12 [2,8,0,1,0,6,0,0,5,4,3] [11] [] t156288 = true := by
  decide +kernel
def t156287 : CertTree := (.conflictDup 5 7 8 10)
theorem t156287_ok : checkTreeNode 12 85 12 [2,8,0,1,0,6,9,5,11,4,3] [] [] t156287 = true := by
  decide +kernel
def t156286 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t156286_ok : checkTreeNode 12 85 12 [2,8,0,1,11,6,9,5,0,4,3] [] [] t156286 = true := by
  decide +kernel
def t156285 : CertTree := (.conflictDup 1 4 5 8)
theorem t156285_ok : checkTreeNode 12 85 12 [2,8,11,1,0,6,9,5,0,4,3] [] [] t156285 = true := by
  decide +kernel
def t156284 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156284_ok : checkTreeNode 12 85 12 [2,8,0,1,0,6,9,5,0,4,3] [11] [] t156284 = true := by
  decide +kernel
def t156283 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156283_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,9,5,11,4,3] [] [] t156283 = true := by
  decide +kernel
def t156282 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156282_ok : checkTreeNode 12 85 12 [2,6,0,1,11,10,9,5,0,4,3] [] [] t156282 = true := by
  decide +kernel
def t156281 : CertTree := (.conflictDup 0 3 5 7)
theorem t156281_ok : checkTreeNode 12 85 12 [2,6,11,1,0,10,9,5,0,4,3] [] [] t156281 = true := by
  decide +kernel
def t156280 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156280_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,9,5,0,4,3] [11] [] t156280 = true := by
  decide +kernel
def t156279 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156279_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,11,5,10,4,3] [] [] t156279 = true := by
  decide +kernel
def t156278 : CertTree := (.advance 3 5 t185197)
theorem t156278_ok : checkTreeNode 12 85 12 [2,6,0,1,11,9,0,5,10,4,3] [] [] t156278 = true := by
  dsimp only [t156278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185197_ok]
  decide +kernel
def t156277 : CertTree := (.conflictDup 1 3 8 11)
theorem t156277_ok : checkTreeNode 12 85 12 [2,6,11,1,0,9,0,5,10,4,3] [] [] t156277 = true := by
  decide +kernel
def t156276 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156276_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,0,5,10,4,3] [11] [] t156276 = true := by
  decide +kernel
def t156275 : CertTree := (.conflictDup 6 8 8 10)
theorem t156275_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,10,5,11,4,3] [] [] t156275 = true := by
  decide +kernel
def t156274 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156274_ok : checkTreeNode 12 85 12 [2,6,0,1,11,9,10,5,0,4,3] [] [] t156274 = true := by
  decide +kernel
def t156273 : CertTree := (.conflictDup 0 3 5 7)
theorem t156273_ok : checkTreeNode 12 85 12 [2,6,11,1,0,9,10,5,0,4,3] [] [] t156273 = true := by
  decide +kernel
def t156272 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156272_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,10,5,0,4,3] [11] [] t156272 = true := by
  decide +kernel
def t156271 : CertTree := (.branch false t185193 [(2,t185194),(6,t185195),(8,t185196)])
theorem t156271_ok : checkTreeNode 12 85 12 [2,6,0,1,10,9,0,5,0,4,3] [] [] t156271 = true := by
  dsimp only [t156271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185193_ok,t185194_ok,t185195_ok,t185196_ok]
  decide +kernel
def t156270 : CertTree := (.dual 10003 [(1429,p 0x1344631431882c418820c2),(2857,p 0x1e318c)] [])
theorem t156270_ok : checkTreeNode 12 85 12 [2,6,0,1,9,0,0,5,11,4,3] [] [] t156270 = true := by
  decide +kernel
def t156269 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t156269_ok : checkTreeNode 12 85 12 [2,6,0,1,9,0,11,5,0,4,3] [] [] t156269 = true := by
  decide +kernel
def t156268 : CertTree := (.branch false t185189 [(2,t185190),(6,t185191),(8,t185192)])
theorem t156268_ok : checkTreeNode 12 85 12 [2,6,0,1,9,11,0,5,0,4,3] [] [] t156268 = true := by
  dsimp only [t156268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185189_ok,t185190_ok,t185191_ok,t185192_ok]
  decide +kernel
def t156267 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t156267_ok : checkTreeNode 12 85 12 [2,6,11,1,9,0,0,5,0,4,3] [] [] t156267 = true := by
  decide +kernel
def t156266 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t156266_ok : checkTreeNode 12 85 12 [2,6,0,1,9,0,0,5,0,4,3] [11] [] t156266 = true := by
  decide +kernel
def t156265 : CertTree := (.branch false t185185 [(2,t185186),(4,t185187),(7,t185188)])
theorem t156265_ok : checkTreeNode 12 85 12 [2,8,0,1,0,6,5,0,9,4,3] [] [] t156265 = true := by
  dsimp only [t156265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185185_ok,t185186_ok,t185187_ok,t185188_ok]
  decide +kernel
def t156264 : CertTree := (.conflictDup 6 8 8 11)
theorem t156264_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,11,9,4,3] [] [] t156264 = true := by
  decide +kernel
def t156263 : CertTree := (.advance 3 5 t185184)
theorem t156263_ok : checkTreeNode 12 85 12 [2,6,0,1,11,10,5,0,9,4,3] [] [] t156263 = true := by
  dsimp only [t156263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185184_ok]
  decide +kernel
def t156262 : CertTree := (.dual 10000 [(1667,p 0x22420e21061a2948),(1666,p 0x44841c314a),(1667,p 0x8420294a)] [])
theorem t156262_ok : checkTreeNode 12 85 12 [2,6,11,1,0,10,5,0,9,4,3] [] [] t156262 = true := by
  decide +kernel
def t156261 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156261_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,0,9,4,3] [11] [] t156261 = true := by
  decide +kernel
def t156260 : CertTree := (.branch false t185180 [(2,t185181),(5,t185182),(7,t185183)])
theorem t156260_ok : checkTreeNode 12 85 12 [2,6,0,1,10,0,5,0,9,4,3] [] [] t156260 = true := by
  dsimp only [t156260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185180_ok,t185181_ok,t185182_ok,t185183_ok]
  decide +kernel
def t156259 : CertTree := (.conflictDup 5 7 8 10)
theorem t156259_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,9,11,4,3] [] [] t156259 = true := by
  decide +kernel
def t156258 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156258_ok : checkTreeNode 12 85 12 [2,6,0,1,11,10,5,9,0,4,3] [] [] t156258 = true := by
  decide +kernel
def t156257 : CertTree := (.dual 2 [(1,p 0x2929162948)] [])
theorem t156257_ok : checkTreeNode 12 85 12 [2,6,11,1,0,10,5,9,0,4,3] [] [] t156257 = true := by
  decide +kernel
def t156256 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156256_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,9,0,4,3] [11] [] t156256 = true := by
  decide +kernel
def t156255 : CertTree := (.conflictDup 6 8 8 10)
theorem t156255_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,5,10,11,4,3] [] [] t156255 = true := by
  decide +kernel
def t156254 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156254_ok : checkTreeNode 12 85 12 [2,6,0,1,11,9,5,10,0,4,3] [] [] t156254 = true := by
  decide +kernel
def t156253 : CertTree := (.dual 2 [(1,p 0x2929162948)] [])
theorem t156253_ok : checkTreeNode 12 85 12 [2,6,11,1,0,9,5,10,0,4,3] [] [] t156253 = true := by
  decide +kernel
def t156252 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156252_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,5,10,0,4,3] [11] [] t156252 = true := by
  decide +kernel
def t156251 : CertTree := (.branch false t185176 [(2,t185177),(7,t185178),(8,t185179)])
theorem t156251_ok : checkTreeNode 12 85 12 [2,6,0,1,10,9,5,0,0,4,3] [] [] t156251 = true := by
  dsimp only [t156251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185176_ok,t185177_ok,t185178_ok,t185179_ok]
  decide +kernel
def t156250 : CertTree := (.branch false t185172 [(2,t185173),(5,t185174),(7,t185175)])
theorem t156250_ok : checkTreeNode 12 85 12 [2,6,0,1,9,0,5,0,11,4,3] [] [] t156250 = true := by
  dsimp only [t156250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185172_ok,t185173_ok,t185174_ok,t185175_ok]
  decide +kernel
def t156249 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t156249_ok : checkTreeNode 12 85 12 [2,6,0,1,9,0,5,11,0,4,3] [] [] t156249 = true := by
  decide +kernel
def t156248 : CertTree := (.branch false t185168 [(2,t185169),(7,t185170),(8,t185171)])
theorem t156248_ok : checkTreeNode 12 85 12 [2,6,0,1,9,11,5,0,0,4,3] [] [] t156248 = true := by
  dsimp only [t156248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185168_ok,t185169_ok,t185170_ok,t185171_ok]
  decide +kernel
def t156247 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t156247_ok : checkTreeNode 12 85 12 [2,6,11,1,9,0,5,0,0,4,3] [] [] t156247 = true := by
  decide +kernel
def t156246 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t156246_ok : checkTreeNode 12 85 12 [2,6,0,1,9,0,5,0,0,4,3] [11] [] t156246 = true := by
  decide +kernel
def t116347 : CertTree := (.branch false t156288 [(2,t156289),(4,t156290),(6,t156291),(7,t156292)])
theorem t116347_ok : checkTreeNode 12 85 11 [2,8,0,1,0,6,0,0,5,4,3] [] [] t116347 = true := by
  dsimp only [t116347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156288_ok,t156289_ok,t156290_ok,t156291_ok,t156292_ok]
  decide +kernel
def t116346 : CertTree := (.branch false t156284 [(2,t156285),(4,t156286),(8,t156287)])
theorem t116346_ok : checkTreeNode 12 85 11 [2,8,0,1,0,6,9,5,0,4,3] [] [] t116346 = true := by
  dsimp only [t116346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156284_ok,t156285_ok,t156286_ok,t156287_ok]
  decide +kernel
def t116345 : CertTree := (.conflictDup 6 8 8 10)
theorem t116345_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,9,5,10,4,3] [] [] t116345 = true := by
  decide +kernel
def t116344 : CertTree := (.branch false t156280 [(2,t156281),(4,t156282),(8,t156283)])
theorem t116344_ok : checkTreeNode 12 85 11 [2,6,0,1,0,10,9,5,0,4,3] [] [] t116344 = true := by
  dsimp only [t116344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156280_ok,t156281_ok,t156282_ok,t156283_ok]
  decide +kernel
def t116343 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116343_ok : checkTreeNode 12 85 11 [2,6,0,1,10,0,9,5,0,4,3] [] [] t116343 = true := by
  decide +kernel
def t116342 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e44d18a40a51852882942)] [])
theorem t116342_ok : checkTreeNode 12 85 11 [2,6,10,1,0,0,9,5,0,4,3] [] [] t116342 = true := by
  decide +kernel
def t116341 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116341_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,9,5,0,4,3] [10] [] t116341 = true := by
  decide +kernel
def t116340 : CertTree := (.branch false t156276 [(2,t156277),(4,t156278),(6,t156279)])
theorem t116340_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,0,5,10,4,3] [] [] t116340 = true := by
  dsimp only [t116340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156276_ok,t156277_ok,t156278_ok,t156279_ok]
  decide +kernel
def t116339 : CertTree := (.branch false t156272 [(2,t156273),(4,t156274),(8,t156275)])
theorem t116339_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,10,5,0,4,3] [] [] t116339 = true := by
  dsimp only [t116339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156272_ok,t156273_ok,t156274_ok,t156275_ok]
  decide +kernel
def t116338 : CertTree := (.advance 3 5 t156271)
theorem t116338_ok : checkTreeNode 12 85 11 [2,6,0,1,10,9,0,5,0,4,3] [] [] t116338 = true := by
  dsimp only [t116338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156271_ok]
  decide +kernel
def t116337 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116337_ok : checkTreeNode 12 85 11 [2,6,10,1,0,9,0,5,0,4,3] [] [] t116337 = true := by
  decide +kernel
def t116336 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116336_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,0,5,0,4,3] [10] [] t116336 = true := by
  decide +kernel
def t116335 : CertTree := (.branch false t156266 [(2,t156267),(5,t156268),(6,t156269),(8,t156270)])
theorem t116335_ok : checkTreeNode 12 85 11 [2,6,0,1,9,0,0,5,0,4,3] [] [] t116335 = true := by
  dsimp only [t116335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156266_ok,t156267_ok,t156268_ok,t156269_ok,t156270_ok]
  decide +kernel
def t116334 : CertTree := (.advance 5 7 t156265)
theorem t116334_ok : checkTreeNode 12 85 11 [2,8,0,1,0,6,5,0,9,4,3] [] [] t116334 = true := by
  dsimp only [t116334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156265_ok]
  decide +kernel
def t116333 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t116333_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,10,9,4,3] [] [] t116333 = true := by
  decide +kernel
def t116332 : CertTree := (.branch false t156261 [(2,t156262),(4,t156263),(7,t156264)])
theorem t116332_ok : checkTreeNode 12 85 11 [2,6,0,1,0,10,5,0,9,4,3] [] [] t116332 = true := by
  dsimp only [t116332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156261_ok,t156262_ok,t156263_ok,t156264_ok]
  decide +kernel
def t116331 : CertTree := (.advance 3 5 t156260)
theorem t116331_ok : checkTreeNode 12 85 11 [2,6,0,1,10,0,5,0,9,4,3] [] [] t116331 = true := by
  dsimp only [t116331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156260_ok]
  decide +kernel
def t116330 : CertTree := (.conflictDup 1 3 8 11)
theorem t116330_ok : checkTreeNode 12 85 11 [2,6,10,1,0,0,5,0,9,4,3] [] [] t116330 = true := by
  decide +kernel
def t116329 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116329_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,0,9,4,3] [10] [] t116329 = true := by
  decide +kernel
def t116328 : CertTree := (.conflictDup 6 8 8 10)
theorem t116328_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,9,10,4,3] [] [] t116328 = true := by
  decide +kernel
def t116327 : CertTree := (.branch false t156256 [(2,t156257),(4,t156258),(8,t156259)])
theorem t116327_ok : checkTreeNode 12 85 11 [2,6,0,1,0,10,5,9,0,4,3] [] [] t116327 = true := by
  dsimp only [t116327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156256_ok,t156257_ok,t156258_ok,t156259_ok]
  decide +kernel
def t116326 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116326_ok : checkTreeNode 12 85 11 [2,6,0,1,10,0,5,9,0,4,3] [] [] t116326 = true := by
  decide +kernel
def t116325 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t116325_ok : checkTreeNode 12 85 11 [2,6,10,1,0,0,5,9,0,4,3] [] [] t116325 = true := by
  decide +kernel
def t116324 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116324_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,9,0,4,3] [10] [] t116324 = true := by
  decide +kernel
def t116323 : CertTree := (.conflictDup 5 7 8 10)
theorem t116323_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,5,0,10,4,3] [] [] t116323 = true := by
  decide +kernel
def t116322 : CertTree := (.branch false t156252 [(2,t156253),(4,t156254),(8,t156255)])
theorem t116322_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,5,10,0,4,3] [] [] t116322 = true := by
  dsimp only [t116322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156252_ok,t156253_ok,t156254_ok,t156255_ok]
  decide +kernel
def t116321 : CertTree := (.advance 3 5 t156251)
theorem t116321_ok : checkTreeNode 12 85 11 [2,6,0,1,10,9,5,0,0,4,3] [] [] t116321 = true := by
  dsimp only [t116321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156251_ok]
  decide +kernel
def t116320 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t116320_ok : checkTreeNode 12 85 11 [2,6,10,1,0,9,5,0,0,4,3] [] [] t116320 = true := by
  decide +kernel
def t116319 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116319_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,5,0,0,4,3] [10] [] t116319 = true := by
  decide +kernel
def t116318 : CertTree := (.branch false t156246 [(2,t156247),(5,t156248),(7,t156249),(8,t156250)])
theorem t116318_ok : checkTreeNode 12 85 11 [2,6,0,1,9,0,5,0,0,4,3] [] [] t116318 = true := by
  dsimp only [t116318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156246_ok,t156247_ok,t156248_ok,t156249_ok,t156250_ok]
  decide +kernel
def t77227 : CertTree := (.advance 0 2 t116347)
theorem t77227_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,0,0,5,4,3] [] [] t77227 = true := by
  dsimp only [t77227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116347_ok]
  decide +kernel
def t77226 : CertTree := (.dual 10000 [(256,p 0x1720e61e39482c418820c2),(1026,p 0x1320e61e31482c418820c2),(513,p 0x2239cc34629020c6)] [])
theorem t77226_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,0,5,9,4,3] [] [] t77226 = true := by
  decide +kernel
def t77225 : CertTree := (.advance 0 2 t116346)
theorem t77225_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,9,5,0,4,3] [] [] t77225 = true := by
  dsimp only [t77225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116346_ok]
  decide +kernel
def t77224 : CertTree := (.conflictDup 0 2 3 5)
theorem t77224_ok : checkTreeNode 12 85 10 [2,8,0,1,9,6,0,5,0,4,3] [] [] t77224 = true := by
  decide +kernel
def t77223 : CertTree := (.conflictDup 0 2 2 4)
theorem t77223_ok : checkTreeNode 12 85 10 [2,8,9,1,0,6,0,5,0,4,3] [] [] t77223 = true := by
  decide +kernel
def t77222 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77222_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,0,5,0,4,3] [9] [] t77222 = true := by
  decide +kernel
def t77221 : CertTree := (.dual 10000 [(256,p 0x2e89e39482c418820c2),(1026,p 0x2689e31482c418820c2),(513,p 0x44f34629020c6)] [])
theorem t77221_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,0,5,9,4,3] [] [] t77221 = true := by
  decide +kernel
def t77220 : CertTree := (.branch false t116341 [(2,t116342),(4,t116343),(5,t116344),(8,t116345)])
theorem t77220_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,9,5,0,4,3] [] [] t77220 = true := by
  dsimp only [t77220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116341_ok,t116342_ok,t116343_ok,t116344_ok,t116345_ok]
  decide +kernel
def t77219 : CertTree := (.branch false t116336 [(2,t116337),(4,t116338),(6,t116339),(8,t116340)])
theorem t77219_ok : checkTreeNode 12 85 10 [2,6,0,1,0,9,0,5,0,4,3] [] [] t77219 = true := by
  dsimp only [t77219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116336_ok,t116337_ok,t116338_ok,t116339_ok,t116340_ok]
  decide +kernel
def t77218 : CertTree := (.advance 3 5 t116335)
theorem t77218_ok : checkTreeNode 12 85 10 [2,6,0,1,9,0,0,5,0,4,3] [] [] t77218 = true := by
  dsimp only [t77218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116335_ok]
  decide +kernel
def t77217 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t77217_ok : checkTreeNode 12 85 10 [2,6,9,1,0,0,0,5,0,4,3] [] [] t77217 = true := by
  decide +kernel
def t77216 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t77216_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,0,5,0,4,3] [9] [] t77216 = true := by
  decide +kernel
def t77215 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t77215_ok : checkTreeNode 12 85 10 [2,0,0,1,0,6,5,9,8,4,3] [] [] t77215 = true := by
  decide +kernel
def t77214 : CertTree := (.conflictDup 4 6 8 11)
theorem t77214_ok : checkTreeNode 12 85 10 [2,0,0,1,9,6,5,0,8,4,3] [] [] t77214 = true := by
  decide +kernel
def t77213 : CertTree := (.dual 10003 [(714,p 0x2e4a0e21061e394818a3122082),(715,p 0x2e4a0e21061e314814a3122082),(1428,p 0x1084)] [])
theorem t77213_ok : checkTreeNode 12 85 10 [2,0,9,1,0,6,5,0,8,4,3] [] [] t77213 = true := by
  decide +kernel
def t77212 : CertTree := (.conflictDup 0 2 5 7)
theorem t77212_ok : checkTreeNode 12 85 10 [2,9,0,1,0,6,5,0,8,4,3] [] [] t77212 = true := by
  decide +kernel
def t77211 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t77211_ok : checkTreeNode 12 85 10 [2,0,0,1,0,6,5,0,8,4,3] [9] [] t77211 = true := by
  decide +kernel
def t77210 : CertTree := (.advance 0 2 t116334)
theorem t77210_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,5,0,9,4,3] [] [] t77210 = true := by
  dsimp only [t77210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116334_ok]
  decide +kernel
def t77209 : CertTree := (.dual 5002 [(326,p 0x5cb4a05a4e2d262241483c518828c2),(109,p 0x5cb4a05a4e25261e39482c418820c2),(326,p 0x20c6)] [])
theorem t77209_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,5,9,0,4,3] [] [] t77209 = true := by
  decide +kernel
def t77208 : CertTree := (.conflictDup 0 2 3 5)
theorem t77208_ok : checkTreeNode 12 85 10 [2,8,0,1,9,6,5,0,0,4,3] [] [] t77208 = true := by
  decide +kernel
def t77207 : CertTree := (.conflictDup 0 2 2 4)
theorem t77207_ok : checkTreeNode 12 85 10 [2,8,9,1,0,6,5,0,0,4,3] [] [] t77207 = true := by
  decide +kernel
def t77206 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77206_ok : checkTreeNode 12 85 10 [2,8,0,1,0,6,5,0,0,4,3] [9] [] t77206 = true := by
  decide +kernel
def t77205 : CertTree := (.branch false t116329 [(2,t116330),(4,t116331),(5,t116332),(7,t116333)])
theorem t77205_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,0,9,4,3] [] [] t77205 = true := by
  dsimp only [t77205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116329_ok,t116330_ok,t116331_ok,t116332_ok,t116333_ok]
  decide +kernel
def t77204 : CertTree := (.branch false t116324 [(2,t116325),(4,t116326),(5,t116327),(8,t116328)])
theorem t77204_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,9,0,4,3] [] [] t77204 = true := by
  dsimp only [t77204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116324_ok,t116325_ok,t116326_ok,t116327_ok,t116328_ok]
  decide +kernel
def t77203 : CertTree := (.branch false t116319 [(2,t116320),(4,t116321),(7,t116322),(8,t116323)])
theorem t77203_ok : checkTreeNode 12 85 10 [2,6,0,1,0,9,5,0,0,4,3] [] [] t77203 = true := by
  dsimp only [t77203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116319_ok,t116320_ok,t116321_ok,t116322_ok,t116323_ok]
  decide +kernel
def t77202 : CertTree := (.advance 3 5 t116318)
theorem t77202_ok : checkTreeNode 12 85 10 [2,6,0,1,9,0,5,0,0,4,3] [] [] t77202 = true := by
  dsimp only [t77202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116318_ok]
  decide +kernel
def t77201 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t77201_ok : checkTreeNode 12 85 10 [2,6,9,1,0,0,5,0,0,4,3] [] [] t77201 = true := by
  decide +kernel
def t77200 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77200_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,0,0,4,3] [9] [] t77200 = true := by
  decide +kernel
def t41796 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t41796_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,0,8,5,4,3] [] [] t41796 = true := by
  decide +kernel
def t41795 : CertTree := (.dual 9999 [(833,p 0x5cb41c4a0c3c72906922082),(1667,p 0x42102c529048a1082),(1667,p 0x1084)] [])
theorem t41795_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,8,0,5,4,3] [] [] t41795 = true := by
  decide +kernel
def t41794 : CertTree := (.conflictDup 3 5 8 10)
theorem t41794_ok : checkTreeNode 12 85 9 [2,0,0,1,8,6,0,0,5,4,3] [] [] t41794 = true := by
  decide +kernel
def t41793 : CertTree := (.conflictDup 2 4 8 10)
theorem t41793_ok : checkTreeNode 12 85 9 [2,0,8,1,0,6,0,0,5,4,3] [] [] t41793 = true := by
  decide +kernel
def t41792 : CertTree := (.advance 8 10 t77227)
theorem t41792_ok : checkTreeNode 12 85 9 [2,8,0,1,0,6,0,0,5,4,3] [] [] t41792 = true := by
  dsimp only [t41792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77227_ok]
  decide +kernel
def t41791 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t41791_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,0,0,5,4,3] [8] [] t41791 = true := by
  decide +kernel
def t41790 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t41790_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,0,5,8,4,3] [] [] t41790 = true := by
  decide +kernel
def t41789 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t41789_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,8,5,0,4,3] [] [] t41789 = true := by
  decide +kernel
def t41788 : CertTree := (.dual 10004 [(417,p 0xb96941728e610728839069a2882),(625,p 0xb96941320e60e72873906922082),(208,p 0xb94940739c48a1082)] [])
theorem t41788_ok : checkTreeNode 12 85 9 [2,0,0,1,8,6,0,5,0,4,3] [] [] t41788 = true := by
  decide +kernel
def t41787 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41787_ok : checkTreeNode 12 85 9 [2,0,8,1,0,6,0,5,0,4,3] [] [] t41787 = true := by
  decide +kernel
def t41786 : CertTree := (.branch false t77222 [(2,t77223),(4,t77224),(6,t77225),(8,t77226)])
theorem t41786_ok : checkTreeNode 12 85 9 [2,8,0,1,0,6,0,5,0,4,3] [] [] t41786 = true := by
  dsimp only [t41786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77222_ok,t77223_ok,t77224_ok,t77225_ok,t77226_ok]
  decide +kernel
def t41785 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t41785_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,0,5,0,4,3] [8] [] t41785 = true := by
  decide +kernel
def t41784 : CertTree := (.branch false t77216 [(2,t77217),(4,t77218),(5,t77219),(6,t77220),(8,t77221)])
theorem t41784_ok : checkTreeNode 12 85 9 [2,6,0,1,0,0,0,5,0,4,3] [] [] t41784 = true := by
  dsimp only [t41784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77216_ok,t77217_ok,t77218_ok,t77219_ok,t77220_ok,t77221_ok]
  decide +kernel
def t41783 : CertTree := (.branch false t77211 [(1,t77212),(2,t77213),(4,t77214),(7,t77215)])
theorem t41783_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,5,0,8,4,3] [] [] t41783 = true := by
  dsimp only [t41783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77211_ok,t77212_ok,t77213_ok,t77214_ok,t77215_ok]
  decide +kernel
def t41782 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t41782_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,5,8,0,4,3] [] [] t41782 = true := by
  decide +kernel
def t41781 : CertTree := (.dual 10002 [(531,p 0x5d72d071283084146962882),(439,p 0x2eb9283884186962882),(151,p 0x5ca42048a1082),(19,p 0x1725080a1082),(15,p 0x1525080a1082),(370,p 0x1521080a1082),(195,p 0x21080a1082),(371,p 0xa1082)] [])
theorem t41781_ok : checkTreeNode 12 85 9 [2,0,0,1,8,6,5,0,0,4,3] [] [] t41781 = true := by
  decide +kernel
def t41780 : CertTree := (.dual 10002 [(556,p 0xbae4a0e21061e394818a3122082),(555,p 0xbae4a0e21061e314814a3122082),(556,p 0x5d3210710830d18a4122082)] [])
theorem t41780_ok : checkTreeNode 12 85 9 [2,0,8,1,0,6,5,0,0,4,3] [] [] t41780 = true := by
  decide +kernel
def t41779 : CertTree := (.branch false t77206 [(2,t77207),(4,t77208),(7,t77209),(8,t77210)])
theorem t41779_ok : checkTreeNode 12 85 9 [2,8,0,1,0,6,5,0,0,4,3] [] [] t41779 = true := by
  dsimp only [t41779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77206_ok,t77207_ok,t77208_ok,t77209_ok,t77210_ok]
  decide +kernel
def t41778 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t41778_ok : checkTreeNode 12 85 9 [2,0,0,1,0,6,5,0,0,4,3] [8] [] t41778 = true := by
  decide +kernel
def t41777 : CertTree := (.branch false t77200 [(2,t77201),(4,t77202),(5,t77203),(7,t77204),(8,t77205)])
theorem t41777_ok : checkTreeNode 12 85 9 [2,6,0,1,0,0,5,0,0,4,3] [] [] t41777 = true := by
  dsimp only [t41777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77200_ok,t77201_ok,t77202_ok,t77203_ok,t77204_ok,t77205_ok]
  decide +kernel
def t20695 : CertTree := (.branch false t41791 [(1,t41792),(2,t41793),(4,t41794),(6,t41795),(7,t41796)])
theorem t20695_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,0,0,5,4,3] [] [] t20695 = true := by
  dsimp only [t20695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41791_ok,t41792_ok,t41793_ok,t41794_ok,t41795_ok,t41796_ok]
  decide +kernel
def t20694 : CertTree := (.branch false t41785 [(1,t41786),(2,t41787),(4,t41788),(6,t41789),(8,t41790)])
theorem t20694_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,0,5,0,4,3] [] [] t20694 = true := by
  dsimp only [t20694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41785_ok,t41786_ok,t41787_ok,t41788_ok,t41789_ok,t41790_ok]
  decide +kernel
def t20693 : CertTree := (.advance 0 2 t41784)
theorem t20693_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,0,5,0,4,3] [] [] t20693 = true := by
  dsimp only [t20693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41784_ok]
  decide +kernel
def t20692 : CertTree := (.branch false t41778 [(1,t41779),(2,t41780),(4,t41781),(7,t41782),(8,t41783)])
theorem t20692_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,5,0,0,4,3] [] [] t20692 = true := by
  dsimp only [t20692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41778_ok,t41779_ok,t41780_ok,t41781_ok,t41782_ok,t41783_ok]
  decide +kernel
def t20691 : CertTree := (.advance 0 2 t41777)
theorem t20691_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,5,0,0,4,3] [] [] t20691 = true := by
  dsimp only [t20691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41777_ok]
  decide +kernel
def t9666 : CertTree := (.dual 20 [(1,p 0x5d13c62905922082),(2,p 0x3cf34529048a1082),(1,p 0xf34529448a1082),(4,p 0xf34529438a1082),(3,p 0xf34529418c6)] [])
theorem t9666_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,6,5,4,3] [] [] t9666 = true := by
  decide +kernel
def t9665 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9665_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,6,0,5,4,3] [] [] t9665 = true := by
  decide +kernel
def t9664 : CertTree := (.advance 9 11 t20695)
theorem t9664_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,0,0,5,4,3] [] [] t9664 = true := by
  dsimp only [t9664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20695_ok]
  decide +kernel
def t9663 : CertTree := (.conflictDup 3 5 9 11)
theorem t9663_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,0,0,5,4,3] [] [] t9663 = true := by
  decide +kernel
def t9662 : CertTree := (.conflictDup 2 4 9 11)
theorem t9662_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,0,0,5,4,3] [] [] t9662 = true := by
  decide +kernel
def t9661 : CertTree := (.dual 10000 [(1111,p 0xba679a31482c418820c2),(1111,p 0x113cd2c529020c6),(2222,p 0x2279a294a),(2223,p 0x1e318c)] [])
theorem t9661_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,0,0,5,4,3] [] [] t9661 = true := by
  decide +kernel
def t9660 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t9660_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,0,5,4,3] [6] [] t9660 = true := by
  decide +kernel
def t9659 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t9659_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,5,6,4,3] [] [] t9659 = true := by
  decide +kernel
def t9658 : CertTree := (.dual 10003 [(526,p 0x172d281693934482906962882),(527,p 0x172d281693913c72905922082),(526,p 0x631848a1082),(1579,p 0x1084)] [])
theorem t9658_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,6,5,0,4,3] [] [] t9658 = true := by
  decide +kernel
def t9657 : CertTree := (.advance 9 11 t20694)
theorem t9657_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,0,5,0,4,3] [] [] t9657 = true := by
  dsimp only [t9657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20694_ok]
  decide +kernel
def t9656 : CertTree := (.conflictDup 3 5 9 11)
theorem t9656_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,0,5,0,4,3] [] [] t9656 = true := by
  decide +kernel
def t9655 : CertTree := (.conflictDup 2 4 9 11)
theorem t9655_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,0,5,0,4,3] [] [] t9655 = true := by
  decide +kernel
def t9654 : CertTree := (.advance 9 11 t20693)
theorem t9654_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,0,5,0,4,3] [] [] t9654 = true := by
  dsimp only [t9654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20693_ok]
  decide +kernel
def t9653 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t9653_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,5,0,4,3] [6] [] t9653 = true := by
  decide +kernel
def t9652 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9652_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,0,6,4,3] [] [] t9652 = true := by
  decide +kernel
def t9651 : CertTree := (.dual 10003 [(526,p 0x172d281693934482906962882),(527,p 0x172d281693913c72905922082),(526,p 0x631848a1082),(1579,p 0x1084)] [])
theorem t9651_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,6,0,4,3] [] [] t9651 = true := by
  decide +kernel
def t9650 : CertTree := (.advance 9 11 t20692)
theorem t9650_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,5,0,0,4,3] [] [] t9650 = true := by
  dsimp only [t9650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20692_ok]
  decide +kernel
def t9649 : CertTree := (.conflictDup 3 5 9 11)
theorem t9649_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,5,0,0,4,3] [] [] t9649 = true := by
  decide +kernel
def t9648 : CertTree := (.conflictDup 2 4 9 11)
theorem t9648_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,5,0,0,4,3] [] [] t9648 = true := by
  decide +kernel
def t9647 : CertTree := (.advance 9 11 t20691)
theorem t9647_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,5,0,0,4,3] [] [] t9647 = true := by
  dsimp only [t9647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20691_ok]
  decide +kernel
def t9646 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t9646_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,0,0,4,3] [6] [] t9646 = true := by
  decide +kernel
def t3867 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t3867_ok : checkTreeNode 12 85 6 [3,4,0,1,5,0,0,0,0,0,2] [] [] t3867 = true := by
  decide +kernel
def t3866 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t3866_ok : checkTreeNode 12 85 6 [3,4,5,1,0,0,0,0,0,0,2] [] [] t3866 = true := by
  decide +kernel
def t3865 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t3865_ok : checkTreeNode 12 85 6 [3,4,0,1,0,0,0,0,0,0,2] [5] [] t3865 = true := by
  decide +kernel
def t3848 : CertTree := (.branch false t9660 [(1,t9661),(2,t9662),(4,t9663),(5,t9664),(6,t9665),(7,t9666)])
theorem t3848_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,0,5,4,3] [] [] t3848 = true := by
  dsimp only [t3848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9660_ok,t9661_ok,t9662_ok,t9663_ok,t9664_ok,t9665_ok,t9666_ok]
  decide +kernel
def t3847 : CertTree := (.branch false t9653 [(1,t9654),(2,t9655),(4,t9656),(5,t9657),(6,t9658),(8,t9659)])
theorem t3847_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,5,0,4,3] [] [] t3847 = true := by
  dsimp only [t3847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9653_ok,t9654_ok,t9655_ok,t9656_ok,t9657_ok,t9658_ok,t9659_ok]
  decide +kernel
def t3846 : CertTree := (.branch false t9646 [(1,t9647),(2,t9648),(4,t9649),(5,t9650),(7,t9651),(8,t9652)])
theorem t3846_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,5,0,0,4,3] [] [] t3846 = true := by
  dsimp only [t3846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9646_ok,t9647_ok,t9648_ok,t9649_ok,t9650_ok,t9651_ok,t9652_ok]
  decide +kernel
end Pure12L85
