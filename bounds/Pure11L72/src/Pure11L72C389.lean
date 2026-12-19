import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225822 : CertTree := (.conflictDup 2 4 7 10)
theorem t225822_ok : checkTreeNode 11 72 16 [1,2,15,8,6,4,9,11,5,7] [] [] t225822 = true := by
  decide +kernel
def t225821 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225821_ok : checkTreeNode 11 72 16 [1,2,0,8,6,4,9,11,5,7] [15] [] t225821 = true := by
  decide +kernel
def t220334 : CertTree := (.conflictDup 0 4 7 9)
theorem t220334_ok : checkTreeNode 11 72 15 [1,2,9,7,0,4,6,14,5,8] [] [] t220334 = true := by
  decide +kernel
def t220333 : CertTree := (.conflictDup 1 4 4 6)
theorem t220333_ok : checkTreeNode 11 72 15 [1,2,9,7,14,4,6,0,5,8] [] [] t220333 = true := by
  decide +kernel
def t220332 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t220332_ok : checkTreeNode 11 72 15 [1,2,9,7,0,4,6,0,5,8] [14] [] t220332 = true := by
  decide +kernel
def t220331 : CertTree := (.branch false t225821 [(2,t225822)])
theorem t220331_ok : checkTreeNode 11 72 15 [1,2,0,8,6,4,9,11,5,7] [] [] t220331 = true := by
  dsimp only [t220331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225821_ok,t225822_ok]
  decide +kernel
def t207692 : CertTree := (.branch false t220332 [(4,t220333),(7,t220334)])
theorem t207692_ok : checkTreeNode 11 72 14 [1,2,9,7,0,4,6,0,5,8] [] [] t207692 = true := by
  dsimp only [t207692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220332_ok,t220333_ok,t220334_ok]
  decide +kernel
def t207691 : CertTree := (.advance 3 5 t220331)
theorem t207691_ok : checkTreeNode 11 72 14 [1,2,0,8,6,4,9,11,5,7] [] [] t207691 = true := by
  dsimp only [t207691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220331_ok]
  decide +kernel
def t183453 : CertTree := (.conflictDup 4 7 7 9)
theorem t183453_ok : checkTreeNode 11 72 13 [1,2,0,9,7,4,6,12,5,8] [] [] t183453 = true := by
  decide +kernel
def t183452 : CertTree := (.dual 2 [(2,p 0x4210)] [])
theorem t183452_ok : checkTreeNode 11 72 13 [1,2,12,9,7,4,6,0,5,8] [] [] t183452 = true := by
  decide +kernel
def t183451 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183451_ok : checkTreeNode 11 72 13 [1,2,0,9,7,4,6,0,5,8] [12] [] t183451 = true := by
  decide +kernel
def t183450 : CertTree := (.advance 8 10 t207692)
theorem t183450_ok : checkTreeNode 11 72 13 [1,2,9,7,0,4,6,0,5,8] [] [] t183450 = true := by
  dsimp only [t183450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207692_ok]
  decide +kernel
def t183449 : CertTree := (.advance 5 7 t207691)
theorem t183449_ok : checkTreeNode 11 72 13 [1,2,0,8,6,4,9,11,5,7] [] [] t183449 = true := by
  dsimp only [t183449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207691_ok]
  decide +kernel
def t183448 : CertTree := (.conflictDup 4 7 7 9)
theorem t183448_ok : checkTreeNode 11 72 13 [1,2,0,9,6,4,7,12,5,8] [] [] t183448 = true := by
  decide +kernel
def t183447 : CertTree := (.conflictDup 0 3 3 5)
theorem t183447_ok : checkTreeNode 11 72 13 [1,2,12,9,6,4,7,0,5,8] [] [] t183447 = true := by
  decide +kernel
def t183446 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183446_ok : checkTreeNode 11 72 13 [1,2,0,9,6,4,7,0,5,8] [12] [] t183446 = true := by
  decide +kernel
def t150950 : CertTree := (.conflictDup 4 7 7 10)
theorem t150950_ok : checkTreeNode 11 72 12 [1,2,0,8,11,4,6,9,5,7] [] [] t150950 = true := by
  decide +kernel
def t150949 : CertTree := (.conflictDup 1 4 7 10)
theorem t150949_ok : checkTreeNode 11 72 12 [1,2,11,8,0,4,6,9,5,7] [] [] t150949 = true := by
  decide +kernel
def t150948 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150948_ok : checkTreeNode 11 72 12 [1,2,0,8,0,4,6,9,5,7] [11] [] t150948 = true := by
  decide +kernel
def t150947 : CertTree := (.conflictDup 3 5 6 8)
theorem t150947_ok : checkTreeNode 11 72 12 [1,2,0,8,9,4,6,11,5,7] [] [] t150947 = true := by
  decide +kernel
def t150946 : CertTree := (.conflictDup 2 4 4 7)
theorem t150946_ok : checkTreeNode 11 72 12 [1,2,11,8,9,4,6,0,5,7] [] [] t150946 = true := by
  decide +kernel
def t150945 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150945_ok : checkTreeNode 11 72 12 [1,2,0,8,9,4,6,0,5,7] [11] [] t150945 = true := by
  decide +kernel
def t150944 : CertTree := (.branch false t183451 [(2,t183452),(7,t183453)])
theorem t150944_ok : checkTreeNode 11 72 12 [1,2,0,9,7,4,6,0,5,8] [] [] t150944 = true := by
  dsimp only [t150944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183451_ok,t183452_ok,t183453_ok]
  decide +kernel
def t150943 : CertTree := (.advance 0 3 t183450)
theorem t150943_ok : checkTreeNode 11 72 12 [1,2,9,7,0,4,6,0,5,8] [] [] t150943 = true := by
  dsimp only [t150943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183450_ok]
  decide +kernel
def t150942 : CertTree := (.conflictDup 3 7 7 10)
theorem t150942_ok : checkTreeNode 11 72 12 [1,2,0,7,8,4,6,11,5,9] [] [] t150942 = true := by
  decide +kernel
def t150941 : CertTree := (.conflictDup 0 3 8 10)
theorem t150941_ok : checkTreeNode 11 72 12 [1,2,11,7,8,4,6,0,5,9] [] [] t150941 = true := by
  decide +kernel
def t150940 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150940_ok : checkTreeNode 11 72 12 [1,2,0,7,8,4,6,0,5,9] [11] [] t150940 = true := by
  decide +kernel
def t150939 : CertTree := (.conflictDup 3 6 6 8)
theorem t150939_ok : checkTreeNode 11 72 12 [1,2,0,9,6,4,11,8,5,7] [] [] t150939 = true := by
  decide +kernel
def t150938 : CertTree := (.conflictDup 2 4 7 10)
theorem t150938_ok : checkTreeNode 11 72 12 [1,2,11,9,6,4,0,8,5,7] [] [] t150938 = true := by
  decide +kernel
def t150937 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150937_ok : checkTreeNode 11 72 12 [1,2,0,9,6,4,0,8,5,7] [11] [] t150937 = true := by
  decide +kernel
def t150936 : CertTree := (.advance 8 10 t183449)
theorem t150936_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,9,11,5,7] [] [] t150936 = true := by
  dsimp only [t150936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183449_ok]
  decide +kernel
def t150935 : CertTree := (.conflictDup 1 3 5 7)
theorem t150935_ok : checkTreeNode 11 72 12 [1,2,11,8,6,4,9,0,5,7] [] [] t150935 = true := by
  decide +kernel
def t150934 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150934_ok : checkTreeNode 11 72 12 [1,2,0,8,6,4,9,0,5,7] [11] [] t150934 = true := by
  decide +kernel
def t150933 : CertTree := (.conflictDup 3 5 5 7)
theorem t150933_ok : checkTreeNode 11 72 12 [1,2,0,9,6,4,11,7,5,8] [] [] t150933 = true := by
  decide +kernel
def t150932 : CertTree := (.conflictDup 1 3 8 10)
theorem t150932_ok : checkTreeNode 11 72 12 [1,2,11,9,6,4,0,7,5,8] [] [] t150932 = true := by
  decide +kernel
def t150931 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150931_ok : checkTreeNode 11 72 12 [1,2,0,9,6,4,0,7,5,8] [11] [] t150931 = true := by
  decide +kernel
def t150930 : CertTree := (.branch false t183446 [(2,t183447),(7,t183448)])
theorem t150930_ok : checkTreeNode 11 72 12 [1,2,0,9,6,4,7,0,5,8] [] [] t150930 = true := by
  dsimp only [t150930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183446_ok,t183447_ok,t183448_ok]
  decide +kernel
def t112246 : CertTree := (.conflictDup 3 5 7 10)
theorem t112246_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,9,7,5,6] [] [] t112246 = true := by
  decide +kernel
def t112245 : CertTree := (.conflictDup 2 4 7 10)
theorem t112245_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,9,7,5,6] [] [] t112245 = true := by
  decide +kernel
def t112244 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112244_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,9,7,5,6] [10] [] t112244 = true := by
  decide +kernel
def t112243 : CertTree := (.conflictDup 3 5 6 8)
theorem t112243_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,10,7,5,6] [] [] t112243 = true := by
  decide +kernel
def t112242 : CertTree := (.conflictDup 2 4 7 10)
theorem t112242_ok : checkTreeNode 11 72 11 [1,2,10,8,9,4,0,7,5,6] [] [] t112242 = true := by
  decide +kernel
def t112241 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t112241_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,0,7,5,6] [10] [] t112241 = true := by
  decide +kernel
def t112240 : CertTree := (.conflictDup 4 6 7 9)
theorem t112240_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,8,9,5,6] [] [] t112240 = true := by
  decide +kernel
def t112239 : CertTree := (.conflictDup 0 4 7 10)
theorem t112239_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,8,9,5,6] [] [] t112239 = true := by
  decide +kernel
def t112238 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112238_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,8,9,5,6] [10] [] t112238 = true := by
  decide +kernel
def t112237 : CertTree := (.conflictDup 4 7 7 10)
theorem t112237_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,8,10,5,6] [] [] t112237 = true := by
  decide +kernel
def t112236 : CertTree := (.conflictDup 1 3 5 7)
theorem t112236_ok : checkTreeNode 11 72 11 [1,2,10,7,9,4,8,0,5,6] [] [] t112236 = true := by
  decide +kernel
def t112235 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112235_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,8,0,5,6] [10] [] t112235 = true := by
  decide +kernel
def t112234 : CertTree := (.conflictDup 5 7 7 9)
theorem t112234_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,10,9,5,6] [] [] t112234 = true := by
  decide +kernel
def t112233 : CertTree := (.conflictDup 0 4 7 10)
theorem t112233_ok : checkTreeNode 11 72 11 [1,2,10,7,8,4,0,9,5,6] [] [] t112233 = true := by
  decide +kernel
def t112232 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t112232_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,0,9,5,6] [10] [] t112232 = true := by
  decide +kernel
def t112231 : CertTree := (.conflictDup 4 7 7 10)
theorem t112231_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,9,10,5,6] [] [] t112231 = true := by
  decide +kernel
def t112230 : CertTree := (.conflictDup 0 3 5 7)
theorem t112230_ok : checkTreeNode 11 72 11 [1,2,10,7,8,4,9,0,5,6] [] [] t112230 = true := by
  decide +kernel
def t112229 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112229_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,9,0,5,6] [10] [] t112229 = true := by
  decide +kernel
def t112228 : CertTree := (.conflictDup 3 5 7 10)
theorem t112228_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,9,6,5,7] [] [] t112228 = true := by
  decide +kernel
def t112227 : CertTree := (.conflictDup 1 3 8 10)
theorem t112227_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,9,6,5,7] [] [] t112227 = true := by
  decide +kernel
def t112226 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112226_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,9,6,5,7] [10] [] t112226 = true := by
  decide +kernel
def t112225 : CertTree := (.conflictDup 3 6 6 9)
theorem t112225_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,10,6,5,7] [] [] t112225 = true := by
  decide +kernel
def t112224 : CertTree := (.conflictDup 1 3 8 10)
theorem t112224_ok : checkTreeNode 11 72 11 [1,2,10,8,9,4,0,6,5,7] [] [] t112224 = true := by
  decide +kernel
def t112223 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112223_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,0,6,5,7] [10] [] t112223 = true := by
  decide +kernel
def t112222 : CertTree := (.conflictDup 5 7 8 10)
theorem t112222_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,10,6,5,9] [] [] t112222 = true := by
  decide +kernel
def t112221 : CertTree := (.conflictDup 0 4 7 10)
theorem t112221_ok : checkTreeNode 11 72 11 [1,2,10,7,8,4,0,6,5,9] [] [] t112221 = true := by
  decide +kernel
def t112220 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112220_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,0,6,5,9] [10] [] t112220 = true := by
  decide +kernel
def t112219 : CertTree := (.branch false t150948 [(2,t150949),(4,t150950)])
theorem t112219_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,6,9,5,7] [] [] t112219 = true := by
  dsimp only [t112219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150948_ok,t150949_ok,t150950_ok]
  decide +kernel
def t112218 : CertTree := (.branch false t150945 [(2,t150946),(7,t150947)])
theorem t112218_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,6,0,5,7] [] [] t112218 = true := by
  dsimp only [t112218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150945_ok,t150946_ok,t150947_ok]
  decide +kernel
def t112217 : CertTree := (.advance 4 6 t150944)
theorem t112217_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,6,0,5,8] [] [] t112217 = true := by
  dsimp only [t112217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150944_ok]
  decide +kernel
def t112216 : CertTree := (.advance 1 3 t150943)
theorem t112216_ok : checkTreeNode 11 72 11 [1,2,9,7,0,4,6,0,5,8] [] [] t112216 = true := by
  dsimp only [t112216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150943_ok]
  decide +kernel
def t112215 : CertTree := (.branch false t150940 [(2,t150941),(7,t150942)])
theorem t112215_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,6,0,5,9] [] [] t112215 = true := by
  dsimp only [t112215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150940_ok,t150941_ok,t150942_ok]
  decide +kernel
def t112214 : CertTree := (.branch false t150937 [(2,t150938),(6,t150939)])
theorem t112214_ok : checkTreeNode 11 72 11 [1,2,0,9,6,4,0,8,5,7] [] [] t112214 = true := by
  dsimp only [t112214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150937_ok,t150938_ok,t150939_ok]
  decide +kernel
def t112213 : CertTree := (.branch false t150934 [(2,t150935),(7,t150936)])
theorem t112213_ok : checkTreeNode 11 72 11 [1,2,0,8,6,4,9,0,5,7] [] [] t112213 = true := by
  dsimp only [t112213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150934_ok,t150935_ok,t150936_ok]
  decide +kernel
def t112212 : CertTree := (.branch false t150931 [(2,t150932),(6,t150933)])
theorem t112212_ok : checkTreeNode 11 72 11 [1,2,0,9,6,4,0,7,5,8] [] [] t112212 = true := by
  dsimp only [t112212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150931_ok,t150932_ok,t150933_ok]
  decide +kernel
def t112211 : CertTree := (.advance 5 7 t150930)
theorem t112211_ok : checkTreeNode 11 72 11 [1,2,0,9,6,4,7,0,5,8] [] [] t112211 = true := by
  dsimp only [t112211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150930_ok]
  decide +kernel
def t112210 : CertTree := (.conflictDup 4 6 7 9)
theorem t112210_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,7,9,5,8] [] [] t112210 = true := by
  decide +kernel
def t112209 : CertTree := (.conflictDup 0 3 8 10)
theorem t112209_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,7,9,5,8] [] [] t112209 = true := by
  decide +kernel
def t112208 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112208_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,7,9,5,8] [10] [] t112208 = true := by
  decide +kernel
def t72807 : CertTree := (.branch false t112244 [(2,t112245),(4,t112246)])
theorem t72807_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,9,7,5,6] [] [] t72807 = true := by
  dsimp only [t72807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112244_ok,t112245_ok,t112246_ok]
  decide +kernel
def t72806 : CertTree := (.branch false t112241 [(2,t112242),(6,t112243)])
theorem t72806_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,0,7,5,6] [] [] t72806 = true := by
  dsimp only [t72806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112241_ok,t112242_ok,t112243_ok]
  decide +kernel
def t72805 : CertTree := (.conflictDup 1 3 8 10)
theorem t72805_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,0,7,5,6] [] [] t72805 = true := by
  decide +kernel
def t72804 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72804_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,0,7,5,6] [9] [] t72804 = true := by
  decide +kernel
def t72803 : CertTree := (.conflictDup 5 7 7 9)
theorem t72803_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,9,8,5,6] [] [] t72803 = true := by
  decide +kernel
def t72802 : CertTree := (.conflictDup 4 6 7 9)
theorem t72802_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,0,8,5,6] [] [] t72802 = true := by
  decide +kernel
def t72801 : CertTree := (.conflictDup 1 3 8 10)
theorem t72801_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,0,8,5,6] [] [] t72801 = true := by
  decide +kernel
def t72800 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72800_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,0,8,5,6] [9] [] t72800 = true := by
  decide +kernel
def t72799 : CertTree := (.branch false t112238 [(2,t112239),(4,t112240)])
theorem t72799_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,9,5,6] [] [] t72799 = true := by
  dsimp only [t72799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112238_ok,t112239_ok,t112240_ok]
  decide +kernel
def t72798 : CertTree := (.branch false t112235 [(2,t112236),(7,t112237)])
theorem t72798_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,8,0,5,6] [] [] t72798 = true := by
  dsimp only [t72798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112235_ok,t112236_ok,t112237_ok]
  decide +kernel
def t72797 : CertTree := (.conflictDup 1 3 8 10)
theorem t72797_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,8,0,5,6] [] [] t72797 = true := by
  decide +kernel
def t72796 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t72796_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,0,5,6] [9] [] t72796 = true := by
  decide +kernel
def t72795 : CertTree := (.branch false t112232 [(2,t112233),(6,t112234)])
theorem t72795_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,9,5,6] [] [] t72795 = true := by
  dsimp only [t72795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112232_ok,t112233_ok,t112234_ok]
  decide +kernel
def t72794 : CertTree := (.branch false t112229 [(2,t112230),(7,t112231)])
theorem t72794_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,9,0,5,6] [] [] t72794 = true := by
  dsimp only [t72794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112229_ok,t112230_ok,t112231_ok]
  decide +kernel
def t72793 : CertTree := (.conflictDup 1 3 8 10)
theorem t72793_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,0,0,5,6] [] [] t72793 = true := by
  decide +kernel
def t72792 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72792_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,0,5,6] [9] [] t72792 = true := by
  decide +kernel
def t72791 : CertTree := (.branch false t112226 [(2,t112227),(4,t112228)])
theorem t72791_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,9,6,5,7] [] [] t72791 = true := by
  dsimp only [t72791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112226_ok,t112227_ok,t112228_ok]
  decide +kernel
def t72790 : CertTree := (.branch false t112223 [(2,t112224),(6,t112225)])
theorem t72790_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,0,6,5,7] [] [] t72790 = true := by
  dsimp only [t72790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112223_ok,t112224_ok,t112225_ok]
  decide +kernel
def t72789 : CertTree := (.conflictDup 0 3 8 10)
theorem t72789_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,0,6,5,7] [] [] t72789 = true := by
  decide +kernel
def t72788 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72788_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,0,6,5,7] [9] [] t72788 = true := by
  decide +kernel
def t72787 : CertTree := (.conflictDup 5 7 8 10)
theorem t72787_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,9,6,5,8] [] [] t72787 = true := by
  decide +kernel
def t72786 : CertTree := (.conflictDup 4 6 8 10)
theorem t72786_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,0,6,5,8] [] [] t72786 = true := by
  decide +kernel
def t72785 : CertTree := (.conflictDup 0 4 7 10)
theorem t72785_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,0,6,5,8] [] [] t72785 = true := by
  decide +kernel
def t72784 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72784_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,0,6,5,8] [9] [] t72784 = true := by
  decide +kernel
def t72783 : CertTree := (.branch false t112220 [(2,t112221),(6,t112222)])
theorem t72783_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,6,5,9] [] [] t72783 = true := by
  dsimp only [t72783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112220_ok,t112221_ok,t112222_ok]
  decide +kernel
def t72782 : CertTree := (.conflictDup 3 5 6 8)
theorem t72782_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,9,6,5,0] [] [] t72782 = true := by
  decide +kernel
def t72781 : CertTree := (.conflictDup 1 3 7 9)
theorem t72781_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,0,6,5,0] [] [] t72781 = true := by
  decide +kernel
def t72780 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t72780_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,6,5,0] [9] [] t72780 = true := by
  decide +kernel
def t72779 : CertTree := (.advance 5 7 t112219)
theorem t72779_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,6,9,5,7] [] [] t72779 = true := by
  dsimp only [t72779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112219_ok]
  decide +kernel
def t72778 : CertTree := (.advance 5 7 t112218)
theorem t72778_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,6,0,5,7] [] [] t72778 = true := by
  dsimp only [t72778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112218_ok]
  decide +kernel
def t72777 : CertTree := (.conflictDup 0 3 8 10)
theorem t72777_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,6,0,5,7] [] [] t72777 = true := by
  decide +kernel
def t72776 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72776_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,6,0,5,7] [9] [] t72776 = true := by
  decide +kernel
def t72775 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t72775_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,6,9,5,8] [] [] t72775 = true := by
  decide +kernel
def t72774 : CertTree := (.advance 5 7 t112217)
theorem t72774_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,6,0,5,8] [] [] t72774 = true := by
  dsimp only [t72774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112217_ok]
  decide +kernel
def t72773 : CertTree := (.conflictDup 1 3 4 6)
theorem t72773_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,6,0,5,8] [] [] t72773 = true := by
  decide +kernel
def t72772 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72772_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,6,0,5,8] [9] [] t72772 = true := by
  decide +kernel
def t72771 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t72771_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,6,9,5,8] [] [] t72771 = true := by
  decide +kernel
def t72770 : CertTree := (.conflictDup 4 6 8 10)
theorem t72770_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,6,0,5,8] [] [] t72770 = true := by
  decide +kernel
def t72769 : CertTree := (.advance 5 7 t112216)
theorem t72769_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,6,0,5,8] [] [] t72769 = true := by
  dsimp only [t72769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112216_ok]
  decide +kernel
def t72768 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72768_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,6,0,5,8] [9] [] t72768 = true := by
  decide +kernel
def t72767 : CertTree := (.advance 5 7 t112215)
theorem t72767_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,6,0,5,9] [] [] t72767 = true := by
  dsimp only [t72767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112215_ok]
  decide +kernel
def t72766 : CertTree := (.conflictDup 3 5 6 8)
theorem t72766_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,6,9,5,0] [] [] t72766 = true := by
  decide +kernel
def t72765 : CertTree := (.conflictDup 1 4 4 7)
theorem t72765_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,6,0,5,0] [] [] t72765 = true := by
  decide +kernel
def t72764 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t72764_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,6,0,5,0] [9] [] t72764 = true := by
  decide +kernel
def t72763 : CertTree := (.conflictDup 5 7 7 9)
theorem t72763_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,9,8,5,7] [] [] t72763 = true := by
  decide +kernel
def t72762 : CertTree := (.advance 4 6 t112214)
theorem t72762_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,0,8,5,7] [] [] t72762 = true := by
  dsimp only [t72762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112214_ok]
  decide +kernel
def t72761 : CertTree := (.conflictDup 0 3 8 10)
theorem t72761_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,0,8,5,7] [] [] t72761 = true := by
  decide +kernel
def t72760 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72760_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,0,8,5,7] [9] [] t72760 = true := by
  decide +kernel
def t72759 : CertTree := (.conflictDup 3 5 7 9)
theorem t72759_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,9,5,7] [] [] t72759 = true := by
  decide +kernel
def t72758 : CertTree := (.advance 4 6 t112213)
theorem t72758_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,9,0,5,7] [] [] t72758 = true := by
  dsimp only [t72758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112213_ok]
  decide +kernel
def t72757 : CertTree := (.conflictDup 0 3 8 10)
theorem t72757_ok : checkTreeNode 11 72 10 [1,2,9,8,6,4,0,0,5,7] [] [] t72757 = true := by
  decide +kernel
def t72756 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72756_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,0,5,7] [9] [] t72756 = true := by
  decide +kernel
def t72755 : CertTree := (.conflictDup 5 7 8 10)
theorem t72755_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,9,7,5,8] [] [] t72755 = true := by
  decide +kernel
def t72754 : CertTree := (.advance 4 6 t112212)
theorem t72754_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,0,7,5,8] [] [] t72754 = true := by
  dsimp only [t72754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112212_ok]
  decide +kernel
def t72753 : CertTree := (.conflictDup 0 3 7 9)
theorem t72753_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,0,7,5,8] [] [] t72753 = true := by
  decide +kernel
def t72752 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72752_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,0,7,5,8] [9] [] t72752 = true := by
  decide +kernel
def t72751 : CertTree := (.conflictDup 3 5 8 10)
theorem t72751_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,7,5,9] [] [] t72751 = true := by
  decide +kernel
def t72750 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t72750_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,9,7,5,0] [] [] t72750 = true := by
  decide +kernel
def t72749 : CertTree := (.conflictDup 0 3 7 9)
theorem t72749_ok : checkTreeNode 11 72 10 [1,2,9,8,6,4,0,7,5,0] [] [] t72749 = true := by
  decide +kernel
def t72748 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t72748_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,7,5,0] [9] [] t72748 = true := by
  decide +kernel
def t72747 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t72747_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,7,9,5,8] [] [] t72747 = true := by
  decide +kernel
def t72746 : CertTree := (.advance 4 6 t112211)
theorem t72746_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,7,0,5,8] [] [] t72746 = true := by
  dsimp only [t72746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112211_ok]
  decide +kernel
def t72745 : CertTree := (.conflictDup 1 3 5 7)
theorem t72745_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,7,0,5,8] [] [] t72745 = true := by
  decide +kernel
def t72744 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72744_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,7,0,5,8] [9] [] t72744 = true := by
  decide +kernel
def t72743 : CertTree := (.conflictDup 5 7 7 9)
theorem t72743_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,9,8,5,7] [] [] t72743 = true := by
  decide +kernel
def t72742 : CertTree := (.conflictDup 4 6 7 9)
theorem t72742_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,0,8,5,7] [] [] t72742 = true := by
  decide +kernel
def t72741 : CertTree := (.conflictDup 0 3 8 10)
theorem t72741_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,0,8,5,7] [] [] t72741 = true := by
  decide +kernel
def t72740 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72740_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,0,8,5,7] [9] [] t72740 = true := by
  decide +kernel
def t72739 : CertTree := (.conflictDup 5 7 8 10)
theorem t72739_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,9,7,5,8] [] [] t72739 = true := by
  decide +kernel
def t72738 : CertTree := (.conflictDup 4 6 8 10)
theorem t72738_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,0,7,5,8] [] [] t72738 = true := by
  decide +kernel
def t72737 : CertTree := (.conflictDup 0 3 7 9)
theorem t72737_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,0,7,5,8] [] [] t72737 = true := by
  decide +kernel
def t72736 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72736_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,0,7,5,8] [9] [] t72736 = true := by
  decide +kernel
def t72735 : CertTree := (.branch false t112208 [(2,t112209),(4,t112210)])
theorem t72735_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,7,9,5,8] [] [] t72735 = true := by
  dsimp only [t72735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112208_ok,t112209_ok,t112210_ok]
  decide +kernel
def t72734 : CertTree := (.conflictDup 4 6 8 10)
theorem t72734_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,7,0,5,8] [] [] t72734 = true := by
  decide +kernel
def t72733 : CertTree := (.conflictDup 1 3 5 7)
theorem t72733_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,7,0,5,8] [] [] t72733 = true := by
  decide +kernel
def t72732 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72732_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,7,0,5,8] [9] [] t72732 = true := by
  decide +kernel
def t40541 : CertTree := (.conflictDup 5 7 7 9)
theorem t40541_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,8,7,5,6] [] [] t40541 = true := by
  decide +kernel
def t40540 : CertTree := (.conflictDup 4 6 7 9)
theorem t40540_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,0,7,5,6] [] [] t40540 = true := by
  decide +kernel
def t40539 : CertTree := (.branch false t72804 [(2,t72805),(4,t72806),(6,t72807)])
theorem t40539_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,0,7,5,6] [] [] t40539 = true := by
  dsimp only [t40539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72804_ok,t72805_ok,t72806_ok,t72807_ok]
  decide +kernel
def t40538 : CertTree := (.conflictDup 0 3 8 10)
theorem t40538_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,0,7,5,6] [] [] t40538 = true := by
  decide +kernel
def t40537 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40537_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,0,7,5,6] [8] [] t40537 = true := by
  decide +kernel
def t40536 : CertTree := (.branch false t72800 [(2,t72801),(4,t72802),(6,t72803)])
theorem t40536_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,8,5,6] [] [] t40536 = true := by
  dsimp only [t40536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72800_ok,t72801_ok,t72802_ok,t72803_ok]
  decide +kernel
def t40535 : CertTree := (.branch false t72796 [(2,t72797),(4,t72798),(7,t72799)])
theorem t40535_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,8,0,5,6] [] [] t40535 = true := by
  dsimp only [t40535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72796_ok,t72797_ok,t72798_ok,t72799_ok]
  decide +kernel
def t40534 : CertTree := (.branch false t72792 [(2,t72793),(6,t72794),(7,t72795)])
theorem t40534_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,0,0,5,6] [] [] t40534 = true := by
  dsimp only [t40534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72792_ok,t72793_ok,t72794_ok,t72795_ok]
  decide +kernel
def t40533 : CertTree := (.conflictDup 0 3 8 10)
theorem t40533_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,0,0,5,6] [] [] t40533 = true := by
  decide +kernel
def t40532 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t40532_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,0,5,6] [8] [] t40532 = true := by
  decide +kernel
def t40531 : CertTree := (.conflictDup 5 7 8 10)
theorem t40531_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,8,6,5,7] [] [] t40531 = true := by
  decide +kernel
def t40530 : CertTree := (.conflictDup 4 6 8 10)
theorem t40530_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,0,6,5,7] [] [] t40530 = true := by
  decide +kernel
def t40529 : CertTree := (.branch false t72788 [(2,t72789),(4,t72790),(6,t72791)])
theorem t40529_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,0,6,5,7] [] [] t40529 = true := by
  dsimp only [t40529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72788_ok,t72789_ok,t72790_ok,t72791_ok]
  decide +kernel
def t40528 : CertTree := (.conflictDup 0 3 7 9)
theorem t40528_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,0,6,5,7] [] [] t40528 = true := by
  decide +kernel
def t40527 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40527_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,0,6,5,7] [8] [] t40527 = true := by
  decide +kernel
def t40526 : CertTree := (.branch false t72784 [(2,t72785),(4,t72786),(6,t72787)])
theorem t40526_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,6,5,8] [] [] t40526 = true := by
  dsimp only [t40526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72784_ok,t72785_ok,t72786_ok,t72787_ok]
  decide +kernel
def t40525 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40525_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,8,6,5,0] [] [] t40525 = true := by
  decide +kernel
def t40524 : CertTree := (.branch false t72780 [(2,t72781),(6,t72782),(9,t72783)])
theorem t40524_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,0,6,5,0] [] [] t40524 = true := by
  dsimp only [t40524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72780_ok,t72781_ok,t72782_ok,t72783_ok]
  decide +kernel
def t40523 : CertTree := (.conflictDup 0 3 7 9)
theorem t40523_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,0,6,5,0] [] [] t40523 = true := by
  decide +kernel
def t40522 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t40522_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,6,5,0] [8] [] t40522 = true := by
  decide +kernel
def t40521 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40521_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,6,8,5,7] [] [] t40521 = true := by
  decide +kernel
def t40520 : CertTree := (.conflictDup 4 6 8 10)
theorem t40520_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,6,0,5,7] [] [] t40520 = true := by
  decide +kernel
def t40519 : CertTree := (.branch false t72776 [(2,t72777),(4,t72778),(7,t72779)])
theorem t40519_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,6,0,5,7] [] [] t40519 = true := by
  dsimp only [t40519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72776_ok,t72777_ok,t72778_ok,t72779_ok]
  decide +kernel
def t40518 : CertTree := (.conflictDup 1 3 5 7)
theorem t40518_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,6,0,5,7] [] [] t40518 = true := by
  decide +kernel
def t40517 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t40517_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,6,0,5,7] [8] [] t40517 = true := by
  decide +kernel
def t40516 : CertTree := (.branch false t72772 [(2,t72773),(3,t72774),(7,t72775)])
theorem t40516_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,6,0,5,8] [] [] t40516 = true := by
  dsimp only [t40516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72772_ok,t72773_ok,t72774_ok,t72775_ok]
  decide +kernel
def t40515 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40515_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,6,8,5,0] [] [] t40515 = true := by
  decide +kernel
def t40514 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40514_ok : checkTreeNode 11 72 9 [1,2,0,8,7,4,6,0,5,0] [] [] t40514 = true := by
  decide +kernel
def t40513 : CertTree := (.conflictDup 1 3 5 7)
theorem t40513_ok : checkTreeNode 11 72 9 [1,2,8,0,7,4,6,0,5,0] [] [] t40513 = true := by
  decide +kernel
def t40512 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40512_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,6,0,5,0] [8] [] t40512 = true := by
  decide +kernel
def t40511 : CertTree := (.branch false t72768 [(2,t72769),(4,t72770),(7,t72771)])
theorem t40511_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,6,0,5,8] [] [] t40511 = true := by
  dsimp only [t40511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72768_ok,t72769_ok,t72770_ok,t72771_ok]
  decide +kernel
def t40510 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40510_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,6,8,5,0] [] [] t40510 = true := by
  decide +kernel
def t40509 : CertTree := (.branch false t72764 [(2,t72765),(7,t72766),(9,t72767)])
theorem t40509_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,6,0,5,0] [] [] t40509 = true := by
  dsimp only [t40509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72764_ok,t72765_ok,t72766_ok,t72767_ok]
  decide +kernel
def t40508 : CertTree := (.conflictDup 1 3 5 7)
theorem t40508_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,6,0,5,0] [] [] t40508 = true := by
  decide +kernel
def t40507 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40507_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,6,0,5,0] [8] [] t40507 = true := by
  decide +kernel
def t40506 : CertTree := (.branch false t72760 [(2,t72761),(3,t72762),(6,t72763)])
theorem t40506_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,8,5,7] [] [] t40506 = true := by
  dsimp only [t40506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72760_ok,t72761_ok,t72762_ok,t72763_ok]
  decide +kernel
def t40505 : CertTree := (.conflictDup 5 7 8 10)
theorem t40505_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,8,0,5,7] [] [] t40505 = true := by
  decide +kernel
def t40504 : CertTree := (.branch false t72756 [(2,t72757),(6,t72758),(7,t72759)])
theorem t40504_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,0,0,5,7] [] [] t40504 = true := by
  dsimp only [t40504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72756_ok,t72757_ok,t72758_ok,t72759_ok]
  decide +kernel
def t40503 : CertTree := (.conflictDup 1 3 4 6)
theorem t40503_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,0,0,5,7] [] [] t40503 = true := by
  decide +kernel
def t40502 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t40502_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,0,5,7] [8] [] t40502 = true := by
  decide +kernel
def t40501 : CertTree := (.branch false t72752 [(2,t72753),(3,t72754),(6,t72755)])
theorem t40501_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,7,5,8] [] [] t40501 = true := by
  dsimp only [t40501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72752_ok,t72753_ok,t72754_ok,t72755_ok]
  decide +kernel
def t40500 : CertTree := (.conflictDup 5 7 7 9)
theorem t40500_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,8,7,5,0] [] [] t40500 = true := by
  decide +kernel
def t40499 : CertTree := (.branch false t72748 [(2,t72749),(6,t72750),(9,t72751)])
theorem t40499_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,0,7,5,0] [] [] t40499 = true := by
  dsimp only [t40499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72748_ok,t72749_ok,t72750_ok,t72751_ok]
  decide +kernel
def t40498 : CertTree := (.conflictDup 1 3 4 6)
theorem t40498_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,0,7,5,0] [] [] t40498 = true := by
  decide +kernel
def t40497 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t40497_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,7,5,0] [8] [] t40497 = true := by
  decide +kernel
def t40496 : CertTree := (.branch false t72744 [(2,t72745),(3,t72746),(7,t72747)])
theorem t40496_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,7,0,5,8] [] [] t40496 = true := by
  dsimp only [t40496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72744_ok,t72745_ok,t72746_ok,t72747_ok]
  decide +kernel
def t40495 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40495_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,7,8,5,0] [] [] t40495 = true := by
  decide +kernel
def t40494 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40494_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,7,0,5,0] [] [] t40494 = true := by
  decide +kernel
def t40493 : CertTree := (.conflictDup 0 3 5 7)
theorem t40493_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,7,0,5,0] [] [] t40493 = true := by
  decide +kernel
def t40492 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40492_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,7,0,5,0] [8] [] t40492 = true := by
  decide +kernel
def t40491 : CertTree := (.conflictDup 3 5 8 10)
theorem t40491_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,0,0,5,8] [] [] t40491 = true := by
  decide +kernel
def t40490 : CertTree := (.conflictDup 3 5 7 9)
theorem t40490_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,0,8,5,0] [] [] t40490 = true := by
  decide +kernel
def t40489 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40489_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,8,0,5,0] [] [] t40489 = true := by
  decide +kernel
def t40488 : CertTree := (.conflictDup 1 3 4 6)
theorem t40488_ok : checkTreeNode 11 72 9 [1,2,8,7,6,4,0,0,5,0] [] [] t40488 = true := by
  decide +kernel
def t40487 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40487_ok : checkTreeNode 11 72 9 [1,2,0,7,6,4,0,0,5,0] [8] [] t40487 = true := by
  decide +kernel
def t40486 : CertTree := (.branch false t72740 [(2,t72741),(4,t72742),(6,t72743)])
theorem t40486_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,8,5,7] [] [] t40486 = true := by
  dsimp only [t40486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72740_ok,t72741_ok,t72742_ok,t72743_ok]
  decide +kernel
def t40485 : CertTree := (.conflictDup 5 7 8 10)
theorem t40485_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,8,0,5,7] [] [] t40485 = true := by
  decide +kernel
def t40484 : CertTree := (.conflictDup 4 6 8 10)
theorem t40484_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,0,0,5,7] [] [] t40484 = true := by
  decide +kernel
def t40483 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t40483_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,0,0,5,7] [] [] t40483 = true := by
  decide +kernel
def t40482 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t40482_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,0,5,7] [8] [] t40482 = true := by
  decide +kernel
def t40481 : CertTree := (.branch false t72736 [(2,t72737),(4,t72738),(6,t72739)])
theorem t40481_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,7,5,8] [] [] t40481 = true := by
  dsimp only [t40481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72736_ok,t72737_ok,t72738_ok,t72739_ok]
  decide +kernel
def t40480 : CertTree := (.conflictDup 5 7 7 9)
theorem t40480_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,8,7,5,0] [] [] t40480 = true := by
  decide +kernel
def t40479 : CertTree := (.conflictDup 4 6 7 9)
theorem t40479_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,0,7,5,0] [] [] t40479 = true := by
  decide +kernel
def t40478 : CertTree := (.dual 10000 [(294,p 0x54a524529054739878a520528c2944),(1471,p 0x15294914a4111ce61e2948),(588,p 0x54a52452903c7398314a),(1176,p 0xa94a48739c294a)] [])
theorem t40478_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,0,7,5,0] [] [] t40478 = true := by
  decide +kernel
def t40477 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t40477_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,7,5,0] [8] [] t40477 = true := by
  decide +kernel
def t40476 : CertTree := (.branch false t72732 [(2,t72733),(4,t72734),(7,t72735)])
theorem t40476_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,7,0,5,8] [] [] t40476 = true := by
  dsimp only [t40476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72732_ok,t72733_ok,t72734_ok,t72735_ok]
  decide +kernel
def t40475 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40475_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,7,8,5,0] [] [] t40475 = true := by
  decide +kernel
def t40474 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40474_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,7,0,5,0] [] [] t40474 = true := by
  decide +kernel
def t40473 : CertTree := (.conflictDup 0 3 5 7)
theorem t40473_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,7,0,5,0] [] [] t40473 = true := by
  decide +kernel
def t40472 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40472_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,7,0,5,0] [8] [] t40472 = true := by
  decide +kernel
def t40471 : CertTree := (.conflictDup 3 5 8 10)
theorem t40471_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,0,0,5,8] [] [] t40471 = true := by
  decide +kernel
def t40470 : CertTree := (.conflictDup 3 5 7 9)
theorem t40470_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,0,8,5,0] [] [] t40470 = true := by
  decide +kernel
def t40469 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40469_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,8,0,5,0] [] [] t40469 = true := by
  decide +kernel
def t40468 : CertTree := (.conflictDup 0 3 4 6)
theorem t40468_ok : checkTreeNode 11 72 9 [1,2,8,6,7,4,0,0,5,0] [] [] t40468 = true := by
  decide +kernel
def t40467 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40467_ok : checkTreeNode 11 72 9 [1,2,0,6,7,4,0,0,5,0] [8] [] t40467 = true := by
  decide +kernel
def t19475 : CertTree := (.branch false t40537 [(2,t40538),(3,t40539),(4,t40540),(6,t40541)])
theorem t19475_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,7,5,6] [] [] t19475 = true := by
  dsimp only [t19475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40537_ok,t40538_ok,t40539_ok,t40540_ok,t40541_ok]
  decide +kernel
def t19474 : CertTree := (.conflictDup 5 7 8 10)
theorem t19474_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,7,0,5,6] [] [] t19474 = true := by
  decide +kernel
def t19473 : CertTree := (.conflictDup 4 6 8 10)
theorem t19473_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,0,0,5,6] [] [] t19473 = true := by
  decide +kernel
def t19472 : CertTree := (.branch false t40532 [(2,t40533),(4,t40534),(6,t40535),(7,t40536)])
theorem t19472_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,0,0,5,6] [] [] t19472 = true := by
  dsimp only [t19472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40532_ok,t40533_ok,t40534_ok,t40535_ok,t40536_ok]
  decide +kernel
def t19471 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t19471_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,0,0,5,6] [] [] t19471 = true := by
  decide +kernel
def t19470 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t19470_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,0,5,6] [7] [] t19470 = true := by
  decide +kernel
def t19469 : CertTree := (.branch false t40527 [(2,t40528),(3,t40529),(4,t40530),(6,t40531)])
theorem t19469_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,6,5,7] [] [] t19469 = true := by
  dsimp only [t19469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40527_ok,t40528_ok,t40529_ok,t40530_ok,t40531_ok]
  decide +kernel
def t19468 : CertTree := (.conflictDup 5 7 7 9)
theorem t19468_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,7,6,5,0] [] [] t19468 = true := by
  decide +kernel
def t19467 : CertTree := (.conflictDup 4 6 7 9)
theorem t19467_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,0,6,5,0] [] [] t19467 = true := by
  decide +kernel
def t19466 : CertTree := (.branch false t40522 [(2,t40523),(4,t40524),(6,t40525),(9,t40526)])
theorem t19466_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,0,6,5,0] [] [] t19466 = true := by
  dsimp only [t19466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40522_ok,t40523_ok,t40524_ok,t40525_ok,t40526_ok]
  decide +kernel
def t19465 : CertTree := (.dual 10000 [(1111,p 0x15294914a4111ce61a58841842082102),(2222,p 0xa94a4911ce61a2108),(2223,p 0x294a162108)] [])
theorem t19465_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,0,6,5,0] [] [] t19465 = true := by
  decide +kernel
def t19464 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t19464_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,6,5,0] [7] [] t19464 = true := by
  decide +kernel
def t19463 : CertTree := (.branch false t40517 [(2,t40518),(3,t40519),(4,t40520),(7,t40521)])
theorem t19463_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,6,0,5,7] [] [] t19463 = true := by
  dsimp only [t19463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40517_ok,t40518_ok,t40519_ok,t40520_ok,t40521_ok]
  decide +kernel
def t19462 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19462_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,6,7,5,0] [] [] t19462 = true := by
  decide +kernel
def t19461 : CertTree := (.branch false t40512 [(2,t40513),(3,t40514),(7,t40515),(9,t40516)])
theorem t19461_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,6,0,5,0] [] [] t19461 = true := by
  dsimp only [t19461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40512_ok,t40513_ok,t40514_ok,t40515_ok,t40516_ok]
  decide +kernel
def t19460 : CertTree := (.branch false t40507 [(2,t40508),(4,t40509),(7,t40510),(9,t40511)])
theorem t19460_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,6,0,5,0] [] [] t19460 = true := by
  dsimp only [t19460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40507_ok,t40508_ok,t40509_ok,t40510_ok,t40511_ok]
  decide +kernel
def t19459 : CertTree := (.conflictDup 0 3 5 7)
theorem t19459_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,6,0,5,0] [] [] t19459 = true := by
  decide +kernel
def t19458 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t19458_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,6,0,5,0] [7] [] t19458 = true := by
  decide +kernel
def t19457 : CertTree := (.branch false t40502 [(2,t40503),(3,t40504),(6,t40505),(7,t40506)])
theorem t19457_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,0,5,7] [] [] t19457 = true := by
  dsimp only [t19457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40502_ok,t40503_ok,t40504_ok,t40505_ok,t40506_ok]
  decide +kernel
def t19456 : CertTree := (.branch false t40497 [(2,t40498),(3,t40499),(6,t40500),(9,t40501)])
theorem t19456_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,7,5,0] [] [] t19456 = true := by
  dsimp only [t19456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40497_ok,t40498_ok,t40499_ok,t40500_ok,t40501_ok]
  decide +kernel
def t19455 : CertTree := (.branch false t40492 [(2,t40493),(3,t40494),(7,t40495),(9,t40496)])
theorem t19455_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,7,0,5,0] [] [] t19455 = true := by
  dsimp only [t19455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40492_ok,t40493_ok,t40494_ok,t40495_ok,t40496_ok]
  decide +kernel
def t19454 : CertTree := (.branch false t40487 [(2,t40488),(6,t40489),(7,t40490),(9,t40491)])
theorem t19454_ok : checkTreeNode 11 72 8 [1,2,0,7,6,4,0,0,5,0] [] [] t19454 = true := by
  dsimp only [t19454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40487_ok,t40488_ok,t40489_ok,t40490_ok,t40491_ok]
  decide +kernel
def t19453 : CertTree := (.conflictDup 0 3 4 6)
theorem t19453_ok : checkTreeNode 11 72 8 [1,2,7,0,6,4,0,0,5,0] [] [] t19453 = true := by
  decide +kernel
def t19452 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t19452_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,0,5,0] [7] [] t19452 = true := by
  decide +kernel
def t19451 : CertTree := (.branch false t40482 [(2,t40483),(4,t40484),(6,t40485),(7,t40486)])
theorem t19451_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,0,5,7] [] [] t19451 = true := by
  dsimp only [t19451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40482_ok,t40483_ok,t40484_ok,t40485_ok,t40486_ok]
  decide +kernel
def t19450 : CertTree := (.branch false t40477 [(2,t40478),(4,t40479),(6,t40480),(9,t40481)])
theorem t19450_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,7,5,0] [] [] t19450 = true := by
  dsimp only [t19450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40477_ok,t40478_ok,t40479_ok,t40480_ok,t40481_ok]
  decide +kernel
def t19449 : CertTree := (.branch false t40472 [(2,t40473),(4,t40474),(7,t40475),(9,t40476)])
theorem t19449_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,7,0,5,0] [] [] t19449 = true := by
  dsimp only [t19449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40472_ok,t40473_ok,t40474_ok,t40475_ok,t40476_ok]
  decide +kernel
def t19448 : CertTree := (.branch false t40467 [(2,t40468),(6,t40469),(7,t40470),(9,t40471)])
theorem t19448_ok : checkTreeNode 11 72 8 [1,2,0,6,7,4,0,0,5,0] [] [] t19448 = true := by
  dsimp only [t19448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40467_ok,t40468_ok,t40469_ok,t40470_ok,t40471_ok]
  decide +kernel
def t19447 : CertTree := (.dual 8 [(1,p 0x54a524aa239cc3452902946),(1,p 0xa94a491447398314a),(2,p 0x529444739c294a),(1,p 0x5294)] [])
theorem t19447_ok : checkTreeNode 11 72 8 [1,2,7,6,0,4,0,0,5,0] [] [] t19447 = true := by
  decide +kernel
def t19446 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t19446_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,0,5,0] [7] [] t19446 = true := by
  decide +kernel
def t7037 : CertTree := (.branch false t19470 [(2,t19471),(3,t19472),(4,t19473),(6,t19474),(7,t19475)])
theorem t7037_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,0,5,6] [] [] t7037 = true := by
  dsimp only [t7037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19470_ok,t19471_ok,t19472_ok,t19473_ok,t19474_ok,t19475_ok]
  decide +kernel
def t7036 : CertTree := (.branch false t19464 [(2,t19465),(3,t19466),(4,t19467),(6,t19468),(9,t19469)])
theorem t7036_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,6,5,0] [] [] t7036 = true := by
  dsimp only [t7036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19464_ok,t19465_ok,t19466_ok,t19467_ok,t19468_ok,t19469_ok]
  decide +kernel
def t7035 : CertTree := (.branch false t19458 [(2,t19459),(3,t19460),(4,t19461),(7,t19462),(9,t19463)])
theorem t7035_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,6,0,5,0] [] [] t7035 = true := by
  dsimp only [t7035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19458_ok,t19459_ok,t19460_ok,t19461_ok,t19462_ok,t19463_ok]
  decide +kernel
def t7034 : CertTree := (.branch false t19452 [(2,t19453),(3,t19454),(6,t19455),(7,t19456),(9,t19457)])
theorem t7034_ok : checkTreeNode 11 72 7 [1,2,0,0,6,4,0,0,5,0] [] [] t7034 = true := by
  dsimp only [t7034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19452_ok,t19453_ok,t19454_ok,t19455_ok,t19456_ok,t19457_ok]
  decide +kernel
def t7033 : CertTree := (.branch false t19446 [(2,t19447),(4,t19448),(6,t19449),(7,t19450),(9,t19451)])
theorem t7033_ok : checkTreeNode 11 72 7 [1,2,0,6,0,4,0,0,5,0] [] [] t7033 = true := by
  dsimp only [t7033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19446_ok,t19447_ok,t19448_ok,t19449_ok,t19450_ok,t19451_ok]
  decide +kernel
def t7032 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t7032_ok : checkTreeNode 11 72 7 [1,2,6,0,0,4,0,0,5,0] [] [] t7032 = true := by
  decide +kernel
def t7031 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t7031_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,0,5,0] [6] [] t7031 = true := by
  decide +kernel
def t2000 : CertTree := (.dual 10000 [(714,p 0x5554c941c79e58a41842082102),(2143,p 0x1555121071e5922106),(1429,p 0x55344841c6962108),(1428,p 0x1525291a294a),(1429,p 0xa528294a)] [])
theorem t2000_ok : checkTreeNode 11 72 6 [1,2,5,0,0,0,4,0,0,0] [] [] t2000 = true := by
  decide +kernel
def t1999 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f34518828c2),(2,p 0xaaaa9483913cd2c418820c2),(2,p 0x2aa94840f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t1999_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,4,0,0,0] [5] [] t1999 = true := by
  decide +kernel
def t1997 : CertTree := (.branch false t7031 [(2,t7032),(3,t7033),(4,t7034),(6,t7035),(7,t7036),(9,t7037)])
theorem t1997_ok : checkTreeNode 11 72 6 [1,2,0,0,0,4,0,0,5,0] [] [] t1997 = true := by
  dsimp only [t1997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7031_ok,t7032_ok,t7033_ok,t7034_ok,t7035_ok,t7036_ok,t7037_ok]
  decide +kernel
end Pure11L72
