import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210246 : CertTree := (.conflictDup 3 7 7 10)
theorem t210246_ok : checkTreeNode 12 85 17 [1,7,0,2,12,10,3,16,6,5,4] [] [] t210246 = true := by
  decide +kernel
def t210245 : CertTree := (.conflictDup 1 4 4 7)
theorem t210245_ok : checkTreeNode 12 85 17 [1,7,16,2,12,10,3,0,6,5,4] [] [] t210245 = true := by
  decide +kernel
def t210244 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210244_ok : checkTreeNode 12 85 17 [1,7,0,2,12,10,3,0,6,5,4] [16] [] t210244 = true := by
  decide +kernel
def t208338 : CertTree := (.branch false t210244 [(2,t210245),(7,t210246)])
theorem t208338_ok : checkTreeNode 12 85 16 [1,7,0,2,12,10,3,0,6,5,4] [] [] t208338 = true := by
  dsimp only [t208338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210244_ok,t210245_ok,t210246_ok]
  decide +kernel
def t208337 : CertTree := (.conflictDup 3 6 7 9)
theorem t208337_ok : checkTreeNode 12 85 16 [1,6,0,2,10,11,3,15,8,5,4] [] [] t208337 = true := by
  decide +kernel
def t208336 : CertTree := (.conflictDup 2 4 8 11)
theorem t208336_ok : checkTreeNode 12 85 16 [1,6,15,2,10,11,3,0,8,5,4] [] [] t208336 = true := by
  decide +kernel
def t208335 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208335_ok : checkTreeNode 12 85 16 [1,6,0,2,10,11,3,0,8,5,4] [15] [] t208335 = true := by
  decide +kernel
def t201972 : CertTree := (.advance 8 11 t208338)
theorem t201972_ok : checkTreeNode 12 85 15 [1,7,0,2,12,10,3,0,6,5,4] [] [] t201972 = true := by
  dsimp only [t201972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208338_ok]
  decide +kernel
def t201971 : CertTree := (.branch false t208335 [(2,t208336),(7,t208337)])
theorem t201971_ok : checkTreeNode 12 85 15 [1,6,0,2,10,11,3,0,8,5,4] [] [] t201971 = true := by
  dsimp only [t201971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208335_ok,t208336_ok,t208337_ok]
  decide +kernel
def t187507 : CertTree := (.advance 3 5 t201972)
theorem t187507_ok : checkTreeNode 12 85 14 [1,7,0,2,12,10,3,0,6,5,4] [] [] t187507 = true := by
  dsimp only [t187507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201972_ok]
  decide +kernel
def t187506 : CertTree := (.advance 5 7 t201971)
theorem t187506_ok : checkTreeNode 12 85 14 [1,6,0,2,10,11,3,0,8,5,4] [] [] t187506 = true := by
  dsimp only [t187506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201971_ok]
  decide +kernel
def t187505 : CertTree := (.conflictDup 4 7 7 9)
theorem t187505_ok : checkTreeNode 12 85 14 [1,6,0,2,12,8,3,13,10,5,4] [] [] t187505 = true := by
  decide +kernel
def t187504 : CertTree := (.conflictDup 1 3 8 11)
theorem t187504_ok : checkTreeNode 12 85 14 [1,6,13,2,12,8,3,0,10,5,4] [] [] t187504 = true := by
  decide +kernel
def t187503 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187503_ok : checkTreeNode 12 85 14 [1,6,0,2,12,8,3,0,10,5,4] [13] [] t187503 = true := by
  decide +kernel
def t187502 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t187502_ok : checkTreeNode 12 85 14 [1,7,0,2,0,9,3,13,5,6,4] [] [] t187502 = true := by
  decide +kernel
def t187501 : CertTree := (.conflictDup 3 5 8 11)
theorem t187501_ok : checkTreeNode 12 85 14 [1,7,0,2,13,9,3,0,5,6,4] [] [] t187501 = true := by
  decide +kernel
def t187500 : CertTree := (.conflictDup 2 4 8 11)
theorem t187500_ok : checkTreeNode 12 85 14 [1,7,13,2,0,9,3,0,5,6,4] [] [] t187500 = true := by
  decide +kernel
def t187499 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t187499_ok : checkTreeNode 12 85 14 [1,7,0,2,0,9,3,0,5,6,4] [13] [] t187499 = true := by
  decide +kernel
def t159938 : CertTree := (.conflictDup 6 8 8 11)
theorem t159938_ok : checkTreeNode 12 85 13 [1,7,0,2,0,10,3,12,6,5,4] [] [] t159938 = true := by
  decide +kernel
def t159937 : CertTree := (.advance 5 7 t187507)
theorem t159937_ok : checkTreeNode 12 85 13 [1,7,0,2,12,10,3,0,6,5,4] [] [] t159937 = true := by
  dsimp only [t159937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187507_ok]
  decide +kernel
def t159936 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t159936_ok : checkTreeNode 12 85 13 [1,7,12,2,0,10,3,0,6,5,4] [] [] t159936 = true := by
  decide +kernel
def t159935 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159935_ok : checkTreeNode 12 85 13 [1,7,0,2,0,10,3,0,6,5,4] [12] [] t159935 = true := by
  decide +kernel
def t159934 : CertTree := (.advance 8 10 t187506)
theorem t159934_ok : checkTreeNode 12 85 13 [1,6,0,2,10,11,3,0,8,5,4] [] [] t159934 = true := by
  dsimp only [t159934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187506_ok]
  decide +kernel
def t159933 : CertTree := (.conflictDup 5 8 8 11)
theorem t159933_ok : checkTreeNode 12 85 13 [1,6,0,2,0,10,3,8,12,5,4] [] [] t159933 = true := by
  decide +kernel
def t159932 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t159932_ok : checkTreeNode 12 85 13 [1,6,0,2,12,10,3,8,0,5,4] [] [] t159932 = true := by
  decide +kernel
def t159931 : CertTree := (.conflictDup 0 4 5 8)
theorem t159931_ok : checkTreeNode 12 85 13 [1,6,12,2,0,10,3,8,0,5,4] [] [] t159931 = true := by
  decide +kernel
def t159930 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t159930_ok : checkTreeNode 12 85 13 [1,6,0,2,0,10,3,8,0,5,4] [12] [] t159930 = true := by
  decide +kernel
def t159929 : CertTree := (.conflictDup 6 8 8 10)
theorem t159929_ok : checkTreeNode 12 85 13 [1,6,0,2,0,8,3,12,10,5,4] [] [] t159929 = true := by
  decide +kernel
def t159928 : CertTree := (.branch false t187503 [(2,t187504),(7,t187505)])
theorem t159928_ok : checkTreeNode 12 85 13 [1,6,0,2,12,8,3,0,10,5,4] [] [] t159928 = true := by
  dsimp only [t159928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187503_ok,t187504_ok,t187505_ok]
  decide +kernel
def t159927 : CertTree := (.conflictDup 0 3 8 11)
theorem t159927_ok : checkTreeNode 12 85 13 [1,6,12,2,0,8,3,0,10,5,4] [] [] t159927 = true := by
  decide +kernel
def t159926 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159926_ok : checkTreeNode 12 85 13 [1,6,0,2,0,8,3,0,10,5,4] [12] [] t159926 = true := by
  decide +kernel
def t159925 : CertTree := (.conflictDup 5 8 8 11)
theorem t159925_ok : checkTreeNode 12 85 13 [1,6,0,2,0,8,3,10,12,5,4] [] [] t159925 = true := by
  decide +kernel
def t159924 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t159924_ok : checkTreeNode 12 85 13 [1,6,0,2,12,8,3,10,0,5,4] [] [] t159924 = true := by
  decide +kernel
def t159923 : CertTree := (.conflictDup 0 4 5 8)
theorem t159923_ok : checkTreeNode 12 85 13 [1,6,12,2,0,8,3,10,0,5,4] [] [] t159923 = true := by
  decide +kernel
def t159922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t159922_ok : checkTreeNode 12 85 13 [1,6,0,2,0,8,3,10,0,5,4] [12] [] t159922 = true := by
  decide +kernel
def t159921 : CertTree := (.branch false t187499 [(2,t187500),(4,t187501),(7,t187502)])
theorem t159921_ok : checkTreeNode 12 85 13 [1,7,0,2,0,9,3,0,5,6,4] [] [] t159921 = true := by
  dsimp only [t159921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187499_ok,t187500_ok,t187501_ok,t187502_ok]
  decide +kernel
def t121270 : CertTree := (.branch false t159935 [(2,t159936),(4,t159937),(7,t159938)])
theorem t121270_ok : checkTreeNode 12 85 12 [1,7,0,2,0,10,3,0,6,5,4] [] [] t121270 = true := by
  dsimp only [t121270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159935_ok,t159936_ok,t159937_ok,t159938_ok]
  decide +kernel
def t121269 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t121269_ok : checkTreeNode 12 85 12 [1,6,0,2,10,0,3,11,8,5,4] [] [] t121269 = true := by
  decide +kernel
def t121268 : CertTree := (.advance 3 5 t159934)
theorem t121268_ok : checkTreeNode 12 85 12 [1,6,0,2,10,11,3,0,8,5,4] [] [] t121268 = true := by
  dsimp only [t121268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159934_ok]
  decide +kernel
def t121267 : CertTree := (.conflictDup 1 3 8 11)
theorem t121267_ok : checkTreeNode 12 85 12 [1,6,11,2,10,0,3,0,8,5,4] [] [] t121267 = true := by
  decide +kernel
def t121266 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121266_ok : checkTreeNode 12 85 12 [1,6,0,2,10,0,3,0,8,5,4] [11] [] t121266 = true := by
  decide +kernel
def t121265 : CertTree := (.branch false t159930 [(2,t159931),(4,t159932),(8,t159933)])
theorem t121265_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,3,8,0,5,4] [] [] t121265 = true := by
  dsimp only [t121265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159930_ok,t159931_ok,t159932_ok,t159933_ok]
  decide +kernel
def t121264 : CertTree := (.branch false t159926 [(2,t159927),(4,t159928),(7,t159929)])
theorem t121264_ok : checkTreeNode 12 85 12 [1,6,0,2,0,8,3,0,10,5,4] [] [] t121264 = true := by
  dsimp only [t121264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159926_ok,t159927_ok,t159928_ok,t159929_ok]
  decide +kernel
def t121263 : CertTree := (.branch false t159922 [(2,t159923),(4,t159924),(8,t159925)])
theorem t121263_ok : checkTreeNode 12 85 12 [1,6,0,2,0,8,3,10,0,5,4] [] [] t121263 = true := by
  dsimp only [t121263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159922_ok,t159923_ok,t159924_ok,t159925_ok]
  decide +kernel
def t121262 : CertTree := (.advance 5 7 t159921)
theorem t121262_ok : checkTreeNode 12 85 12 [1,7,0,2,0,9,3,0,5,6,4] [] [] t121262 = true := by
  dsimp only [t121262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159921_ok]
  decide +kernel
def t84289 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84289_ok : checkTreeNode 12 85 11 [1,7,0,2,0,0,3,10,6,5,4] [] [] t84289 = true := by
  decide +kernel
def t84288 : CertTree := (.advance 8 10 t121270)
theorem t84288_ok : checkTreeNode 12 85 11 [1,7,0,2,0,10,3,0,6,5,4] [] [] t84288 = true := by
  dsimp only [t84288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121270_ok]
  decide +kernel
def t84287 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t84287_ok : checkTreeNode 12 85 11 [1,7,0,2,10,0,3,0,6,5,4] [] [] t84287 = true := by
  decide +kernel
def t84286 : CertTree := (.dual 8 [(1,p 0x1729072278e520528c2944),(1,p 0x318c)] [])
theorem t84286_ok : checkTreeNode 12 85 11 [1,7,10,2,0,0,3,0,6,5,4] [] [] t84286 = true := by
  decide +kernel
def t84285 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84285_ok : checkTreeNode 12 85 11 [1,7,0,2,0,0,3,0,6,5,4] [10] [] t84285 = true := by
  decide +kernel
def t84284 : CertTree := (.conflictDup 6 8 8 10)
theorem t84284_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,3,10,8,5,4] [] [] t84284 = true := by
  decide +kernel
def t84283 : CertTree := (.conflictDup 5 7 8 10)
theorem t84283_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,3,0,8,5,4] [] [] t84283 = true := by
  decide +kernel
def t84282 : CertTree := (.branch false t121266 [(2,t121267),(5,t121268),(7,t121269)])
theorem t84282_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,3,0,8,5,4] [] [] t84282 = true := by
  dsimp only [t84282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121266_ok,t121267_ok,t121268_ok,t121269_ok]
  decide +kernel
def t84281 : CertTree := (.conflictDup 0 3 8 11)
theorem t84281_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,3,0,8,5,4] [] [] t84281 = true := by
  decide +kernel
def t84280 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84280_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,3,0,8,5,4] [10] [] t84280 = true := by
  decide +kernel
def t84279 : CertTree := (.dual 10000 [(256,p 0x89e39482c418820c2),(1026,p 0x89e31482c418820c2),(513,p 0xf34629020c6)] [])
theorem t84279_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,3,8,10,5,4] [] [] t84279 = true := by
  decide +kernel
def t84278 : CertTree := (.advance 6 8 t121265)
theorem t84278_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,3,8,0,5,4] [] [] t84278 = true := by
  dsimp only [t84278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121265_ok]
  decide +kernel
def t84277 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t84277_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,3,8,0,5,4] [] [] t84277 = true := by
  decide +kernel
def t84276 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t84276_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,3,8,0,5,4] [] [] t84276 = true := by
  decide +kernel
def t84275 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84275_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,3,8,0,5,4] [10] [] t84275 = true := by
  decide +kernel
def t84274 : CertTree := (.advance 5 7 t121264)
theorem t84274_ok : checkTreeNode 12 85 11 [1,6,0,2,0,8,3,0,10,5,4] [] [] t84274 = true := by
  dsimp only [t84274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121264_ok]
  decide +kernel
def t84273 : CertTree := (.advance 5 7 t121263)
theorem t84273_ok : checkTreeNode 12 85 11 [1,6,0,2,0,8,3,10,0,5,4] [] [] t84273 = true := by
  dsimp only [t84273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121263_ok]
  decide +kernel
def t84272 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t84272_ok : checkTreeNode 12 85 11 [1,6,0,2,10,8,3,0,0,5,4] [] [] t84272 = true := by
  decide +kernel
def t84271 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t84271_ok : checkTreeNode 12 85 11 [1,6,10,2,0,8,3,0,0,5,4] [] [] t84271 = true := by
  decide +kernel
def t84270 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84270_ok : checkTreeNode 12 85 11 [1,6,0,2,0,8,3,0,0,5,4] [10] [] t84270 = true := by
  decide +kernel
def t84269 : CertTree := (.advance 8 10 t121262)
theorem t84269_ok : checkTreeNode 12 85 11 [1,7,0,2,0,9,3,0,5,6,4] [] [] t84269 = true := by
  dsimp only [t84269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121262_ok]
  decide +kernel
def t84268 : CertTree := (.dual 10002 [(417,p 0x22414834618830c2),(416,p 0x1e394824418820c2),(417,p 0x1a314824418820c2)] [])
theorem t84268_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,3,10,8,7,4] [] [] t84268 = true := by
  decide +kernel
def t84267 : CertTree := (.conflictDup 4 6 8 11)
theorem t84267_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,3,0,8,7,4] [] [] t84267 = true := by
  decide +kernel
def t84266 : CertTree := (.conflictDup 1 3 8 10)
theorem t84266_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,3,0,8,7,4] [] [] t84266 = true := by
  decide +kernel
def t84265 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84265_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,3,0,8,7,4] [10] [] t84265 = true := by
  decide +kernel
def t48363 : CertTree := (.branch false t84285 [(2,t84286),(4,t84287),(5,t84288),(7,t84289)])
theorem t48363_ok : checkTreeNode 12 85 10 [1,7,0,2,0,0,3,0,6,5,4] [] [] t48363 = true := by
  dsimp only [t48363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84285_ok,t84286_ok,t84287_ok,t84288_ok,t84289_ok]
  decide +kernel
def t48362 : CertTree := (.branch false t84280 [(2,t84281),(4,t84282),(5,t84283),(7,t84284)])
theorem t48362_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,3,0,8,5,4] [] [] t48362 = true := by
  dsimp only [t48362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84280_ok,t84281_ok,t84282_ok,t84283_ok,t84284_ok]
  decide +kernel
def t48361 : CertTree := (.branch false t84275 [(2,t84276),(4,t84277),(5,t84278),(8,t84279)])
theorem t48361_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,3,8,0,5,4] [] [] t48361 = true := by
  dsimp only [t48361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84275_ok,t84276_ok,t84277_ok,t84278_ok,t84279_ok]
  decide +kernel
def t48360 : CertTree := (.branch false t84270 [(2,t84271),(4,t84272),(7,t84273),(8,t84274)])
theorem t48360_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,3,0,0,5,4] [] [] t48360 = true := by
  dsimp only [t48360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84270_ok,t84271_ok,t84272_ok,t84273_ok,t84274_ok]
  decide +kernel
def t48359 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48359_ok : checkTreeNode 12 85 10 [1,7,0,2,0,0,3,9,5,6,4] [] [] t48359 = true := by
  decide +kernel
def t48358 : CertTree := (.advance 9 11 t84269)
theorem t48358_ok : checkTreeNode 12 85 10 [1,7,0,2,0,9,3,0,5,6,4] [] [] t48358 = true := by
  dsimp only [t48358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84269_ok]
  decide +kernel
def t48357 : CertTree := (.conflictDup 3 5 8 10)
theorem t48357_ok : checkTreeNode 12 85 10 [1,7,0,2,9,0,3,0,5,6,4] [] [] t48357 = true := by
  decide +kernel
def t48356 : CertTree := (.conflictDup 2 4 8 10)
theorem t48356_ok : checkTreeNode 12 85 10 [1,7,9,2,0,0,3,0,5,6,4] [] [] t48356 = true := by
  decide +kernel
def t48355 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48355_ok : checkTreeNode 12 85 10 [1,7,0,2,0,0,3,0,5,6,4] [9] [] t48355 = true := by
  decide +kernel
def t48354 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t48354_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,3,9,8,7,4] [] [] t48354 = true := by
  decide +kernel
def t48353 : CertTree := (.branch false t84265 [(2,t84266),(4,t84267),(7,t84268)])
theorem t48353_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,3,0,8,7,4] [] [] t48353 = true := by
  dsimp only [t48353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84265_ok,t84266_ok,t84267_ok,t84268_ok]
  decide +kernel
def t48352 : CertTree := (.conflictDup 3 5 9 11)
theorem t48352_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,3,0,8,7,4] [] [] t48352 = true := by
  decide +kernel
def t48351 : CertTree := (.conflictDup 2 4 9 11)
theorem t48351_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,3,0,8,7,4] [] [] t48351 = true := by
  decide +kernel
def t48350 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48350_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,3,0,8,7,4] [9] [] t48350 = true := by
  decide +kernel
def t24798 : CertTree := (.advance 9 11 t48363)
theorem t24798_ok : checkTreeNode 12 85 9 [1,7,0,2,0,0,3,0,6,5,4] [] [] t24798 = true := by
  dsimp only [t24798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48363_ok]
  decide +kernel
def t24797 : CertTree := (.advance 9 11 t48362)
theorem t24797_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,3,0,8,5,4] [] [] t24797 = true := by
  dsimp only [t24797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48362_ok]
  decide +kernel
def t24796 : CertTree := (.advance 9 11 t48361)
theorem t24796_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,3,8,0,5,4] [] [] t24796 = true := by
  dsimp only [t24796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48361_ok]
  decide +kernel
def t24795 : CertTree := (.advance 9 11 t48360)
theorem t24795_ok : checkTreeNode 12 85 9 [1,6,0,2,0,8,3,0,0,5,4] [] [] t24795 = true := by
  dsimp only [t24795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48360_ok]
  decide +kernel
def t24794 : CertTree := (.dual 20 [(1,p 0xbae5a0e4c831441883c518828c2),(1,p 0xbae520e44731439882c518828c2),(1,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t24794_ok : checkTreeNode 12 85 9 [1,6,0,2,8,0,3,0,0,5,4] [] [] t24794 = true := by
  decide +kernel
def t24793 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t24793_ok : checkTreeNode 12 85 9 [1,6,8,2,0,0,3,0,0,5,4] [] [] t24793 = true := by
  decide +kernel
def t24792 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24792_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,3,0,0,5,4] [8] [] t24792 = true := by
  decide +kernel
def t24791 : CertTree := (.branch false t48355 [(2,t48356),(4,t48357),(5,t48358),(7,t48359)])
theorem t24791_ok : checkTreeNode 12 85 9 [1,7,0,2,0,0,3,0,5,6,4] [] [] t24791 = true := by
  dsimp only [t24791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48355_ok,t48356_ok,t48357_ok,t48358_ok,t48359_ok]
  decide +kernel
def t24790 : CertTree := (.branch false t48350 [(2,t48351),(4,t48352),(5,t48353),(7,t48354)])
theorem t24790_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,3,0,8,7,4] [] [] t24790 = true := by
  dsimp only [t24790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48350_ok,t48351_ok,t48352_ok,t48353_ok,t48354_ok]
  decide +kernel
def t24789 : CertTree := (.conflictDup 6 8 9 11)
theorem t24789_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,3,8,0,7,4] [] [] t24789 = true := by
  decide +kernel
def t24788 : CertTree := (.conflictDup 5 7 9 11)
theorem t24788_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,3,0,0,7,4] [] [] t24788 = true := by
  decide +kernel
def t24787 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24787_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,3,0,0,7,4] [] [] t24787 = true := by
  decide +kernel
def t24786 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t24786_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,3,0,0,7,4] [] [] t24786 = true := by
  decide +kernel
def t24785 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24785_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,3,0,0,7,4] [8] [] t24785 = true := by
  decide +kernel
def t12073 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12073_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,3,7,6,5,4] [] [] t12073 = true := by
  decide +kernel
def t12072 : CertTree := (.dual 20 [(2,p 0x5cb41c4a0c3c72905922082),(3,p 0x2c529048a1082),(1,p 0xa1082)] [])
theorem t12072_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,3,0,6,5,4] [] [] t12072 = true := by
  decide +kernel
def t12071 : CertTree := (.conflictDup 3 5 9 11)
theorem t12071_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,3,0,6,5,4] [] [] t12071 = true := by
  decide +kernel
def t12070 : CertTree := (.conflictDup 2 4 9 11)
theorem t12070_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,3,0,6,5,4] [] [] t12070 = true := by
  decide +kernel
def t12069 : CertTree := (.advance 0 2 t24798)
theorem t12069_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,3,0,6,5,4] [] [] t12069 = true := by
  dsimp only [t12069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24798_ok]
  decide +kernel
def t12068 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t12068_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,3,0,6,5,4] [7] [] t12068 = true := by
  decide +kernel
def t12067 : CertTree := (.branch false t24792 [(2,t24793),(4,t24794),(5,t24795),(7,t24796),(8,t24797)])
theorem t12067_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,3,0,0,5,4] [] [] t12067 = true := by
  dsimp only [t12067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24792_ok,t24793_ok,t24794_ok,t24795_ok,t24796_ok,t24797_ok]
  decide +kernel
def t12066 : CertTree := (.conflictDup 6 8 9 11)
theorem t12066_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,3,7,5,6,4] [] [] t12066 = true := by
  decide +kernel
def t12065 : CertTree := (.conflictDup 5 7 9 11)
theorem t12065_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,3,0,5,6,4] [] [] t12065 = true := by
  decide +kernel
def t12064 : CertTree := (.dual 10002 [(213,p 0x5cb41c98e62873105962882),(425,p 0x5cb41c88e62873105962882),(213,p 0x5cb41c88e62873105962082),(426,p 0x4c941c88e62873104922082),(425,p 0x1cc60a1082)] [])
theorem t12064_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,3,0,5,6,4] [] [] t12064 = true := by
  decide +kernel
def t12063 : CertTree := (.dual 10002 [(417,p 0x5cb41c99e39481ca3162882),(833,p 0x5c941c89e314814a3122082),(417,p 0xf14a50e1882)] [])
theorem t12063_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,3,0,5,6,4] [] [] t12063 = true := by
  decide +kernel
def t12062 : CertTree := (.advance 0 2 t24791)
theorem t12062_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,3,0,5,6,4] [] [] t12062 = true := by
  dsimp only [t12062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24791_ok]
  decide +kernel
def t12061 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t12061_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,3,0,5,6,4] [7] [] t12061 = true := by
  decide +kernel
def t12060 : CertTree := (.branch false t24785 [(2,t24786),(4,t24787),(5,t24788),(7,t24789),(8,t24790)])
theorem t12060_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,3,0,0,7,4] [] [] t12060 = true := by
  dsimp only [t12060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24785_ok,t24786_ok,t24787_ok,t24788_ok,t24789_ok,t24790_ok]
  decide +kernel
def t12059 : CertTree := (.dual 9999 [(270,p 0x2e5a925cb41c99e39482c518828c2),(271,p 0x2e5a925ca41c99e39482c418820c2),(810,p 0x2e5a9254941c89e39482c418820c2)] [])
theorem t12059_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,3,0,7,0,4] [] [] t12059 = true := by
  decide +kernel
def t12058 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t12058_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,3,7,0,0,4] [] [] t12058 = true := by
  decide +kernel
def t12057 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t12057_ok : checkTreeNode 12 85 8 [1,5,0,2,0,7,3,0,0,0,4] [] [] t12057 = true := by
  decide +kernel
def t12056 : CertTree := (.dual 9999 [(833,p 0x2ebae520e4c831439882c518828c2),(278,p 0x2ebaa4a0e44731439882c518828c2),(556,p 0x5494a4318c),(277,p 0x2a4a52)] [])
theorem t12056_ok : checkTreeNode 12 85 8 [1,5,0,2,7,0,3,0,0,0,4] [] [] t12056 = true := by
  decide +kernel
def t12055 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t12055_ok : checkTreeNode 12 85 8 [1,5,7,2,0,0,3,0,0,0,4] [] [] t12055 = true := by
  decide +kernel
def t12054 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t12054_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,3,0,0,0,4] [7] [] t12054 = true := by
  decide +kernel
def t5020 : CertTree := (.branch false t12068 [(1,t12069),(2,t12070),(4,t12071),(5,t12072),(7,t12073)])
theorem t5020_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,3,0,6,5,4] [] [] t5020 = true := by
  dsimp only [t5020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12068_ok,t12069_ok,t12070_ok,t12071_ok,t12072_ok,t12073_ok]
  decide +kernel
def t5019 : CertTree := (.conflictDup 6 8 9 11)
theorem t5019_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,3,6,0,5,4] [] [] t5019 = true := by
  decide +kernel
def t5018 : CertTree := (.conflictDup 5 7 9 11)
theorem t5018_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,3,0,0,5,4] [] [] t5018 = true := by
  decide +kernel
def t5017 : CertTree := (.dual 10003 [(29,p 0x175cb41cb96628b31079e3882),(683,p 0x175cb41c99062873106962882),(269,p 0x1754941c89062873106962882),(9,p 0x174c841c78e628731058e1882),(1000,p 0x25290a1082)] [])
theorem t5017_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,3,0,0,5,4] [] [] t5017 = true := by
  decide +kernel
def t5016 : CertTree := (.dual 10000 [(263,p 0x175cb41c89e39481ca3162882),(921,p 0x175c941c89e314814a3122082),(395,p 0x1744841c89a294814a3122082),(526,p 0x318c)] [])
theorem t5016_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,3,0,0,5,4] [] [] t5016 = true := by
  decide +kernel
def t5015 : CertTree := (.advance 0 2 t12067)
theorem t5015_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,3,0,0,5,4] [] [] t5015 = true := by
  dsimp only [t5015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12067_ok]
  decide +kernel
def t5014 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t5014_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,3,0,0,5,4] [6] [] t5014 = true := by
  decide +kernel
def t5013 : CertTree := (.branch false t12061 [(1,t12062),(2,t12063),(4,t12064),(5,t12065),(7,t12066)])
theorem t5013_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,3,0,5,6,4] [] [] t5013 = true := by
  dsimp only [t5013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12061_ok,t12062_ok,t12063_ok,t12064_ok,t12065_ok,t12066_ok]
  decide +kernel
def t5012 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t5012_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,3,6,5,0,4] [] [] t5012 = true := by
  decide +kernel
def t5011 : CertTree := (.dual 10003 [(714,p 0x2e5a925c941c4a0c3c72905922082),(715,p 0x2e5a9254941c420c3c72905922082),(1428,p 0xa5281084)] [])
theorem t5011_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,3,0,5,0,4] [] [] t5011 = true := by
  decide +kernel
def t5010 : CertTree := (.dual 10003 [(29,p 0x2e5a925cb41cb96628b31079e3882),(683,p 0x2e5a925cb41c99062873106962882),(269,p 0x2e5a9254941c89062873106962882),(9,p 0x2e5a924c841c78e628731058e1882),(1000,p 0x2d4a0a1082)] [])
theorem t5010_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,3,0,5,0,4] [] [] t5010 = true := by
  decide +kernel
def t5009 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t5009_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,3,0,5,0,4] [] [] t5009 = true := by
  decide +kernel
def t5008 : CertTree := (.dual 10003 [(714,p 0x2e5a925ca41c89e39482c418820c2),(715,p 0x2e5a9254941c89e39482c418820c2),(1428,p 0x5294)] [])
theorem t5008_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,3,0,5,0,4] [] [] t5008 = true := by
  decide +kernel
def t5007 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t5007_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,3,0,5,0,4] [6] [] t5007 = true := by
  decide +kernel
def t5006 : CertTree := (.branch false t12054 [(2,t12055),(4,t12056),(5,t12057),(7,t12058),(8,t12059),(9,t12060)])
theorem t5006_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,3,0,0,0,4] [] [] t5006 = true := by
  dsimp only [t5006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12054_ok,t12055_ok,t12056_ok,t12057_ok,t12058_ok,t12059_ok,t12060_ok]
  decide +kernel
def t1766 : CertTree := (.branch false t5014 [(1,t5015),(2,t5016),(4,t5017),(5,t5018),(7,t5019),(8,t5020)])
theorem t1766_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,3,0,0,5,4] [] [] t1766 = true := by
  dsimp only [t1766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5014_ok,t5015_ok,t5016_ok,t5017_ok,t5018_ok,t5019_ok,t5020_ok]
  decide +kernel
def t1765 : CertTree := (.branch false t5007 [(1,t5008),(2,t5009),(4,t5010),(5,t5011),(7,t5012),(9,t5013)])
theorem t1765_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,3,0,5,0,4] [] [] t1765 = true := by
  dsimp only [t1765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5007_ok,t5008_ok,t5009_ok,t5010_ok,t5011_ok,t5012_ok,t5013_ok]
  decide +kernel
def t1764 : CertTree := (.dual 10000 [(606,p 0x5d72d281693934482906962882),(303,p 0x5d72d281293913462905922082),(303,p 0x2eb9694113462904922082),(303,p 0x5a9418c60a1082),(455,p 0xb5281084)] [])
theorem t1764_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,3,5,0,0,4] [] [] t1764 = true := by
  decide +kernel
def t1763 : CertTree := (.dual 10002 [(1111,p 0x5d754941c4a0c3c72904922082),(556,p 0x5d74c841c420c3c72904922082)] [])
theorem t1763_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,3,0,0,0,4] [] [] t1763 = true := by
  decide +kernel
def t1762 : CertTree := (.dual 400 [(22,p 0x5d75cb41c89062883106962882),(2,p 0x5d75cb41c88e62873105962882),(18,p 0x5d75c941c78e62873105962882),(13,p 0x5d721081a318a18c40a1082),(19,p 0xba6421018c60a1082)] [])
theorem t1762_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,3,0,0,0,4] [] [] t1762 = true := by
  decide +kernel
def t1761 : CertTree := (.dual 10002 [(833,p 0x5d75c941c89e314814a3122082),(834,p 0x5d74c941c89e314814a3122082)] [])
theorem t1761_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,3,0,0,0,4] [] [] t1761 = true := by
  decide +kernel
def t1760 : CertTree := (.advance 0 2 t5006)
theorem t1760_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,3,0,0,0,4] [] [] t1760 = true := by
  dsimp only [t1760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5006_ok]
  decide +kernel
def t1759 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t1759_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,3,0,0,0,4] [5] [] t1759 = true := by
  decide +kernel
def t462 : CertTree := (.branch false t1759 [(1,t1760),(2,t1761),(4,t1762),(5,t1763),(7,t1764),(8,t1765),(9,t1766)])
theorem t462_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,3,0,0,0,4] [] [] t462 = true := by
  dsimp only [t462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1759_ok,t1760_ok,t1761_ok,t1762_ok,t1763_ok,t1764_ok,t1765_ok,t1766_ok]
  decide +kernel
def t461 : CertTree := (.dual 10003 [(1429,p 0x172d6a2ea9483913c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t461_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,3,0,0,4,0] [] [] t461 = true := by
  decide +kernel
def t460 : CertTree := (.dual 10003 [(952,p 0x175cb524b9483913c72905922082),(477,p 0x175cb52499283913c72905922082),(1428,p 0x5ca5281084)] [])
theorem t460_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,3,0,4,0,0] [] [] t460 = true := by
  decide +kernel
def t459 : CertTree := (.dual 25 [(1,p 0x175d72d2816939544829069a2882),(2,p 0x175d72d281293913c62905922082),(2,p 0x17294a0a1082)] [])
theorem t459_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,3,4,0,0,0] [] [] t459 = true := by
  decide +kernel
def t458 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c420c3c72905922082),(477,p 0x175d74c941c420c3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t458_ok : checkTreeNode 12 85 5 [1,0,0,2,0,4,3,0,0,0,0] [] [] t458 = true := by
  decide +kernel
def t457 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c88e62873105922082),(477,p 0x175d74c941c88e62873105922082),(1428,p 0x5ca5281084)] [])
theorem t457_ok : checkTreeNode 12 85 5 [1,0,0,2,4,0,3,0,0,0,0] [] [] t457 = true := by
  decide +kernel
def t456 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c89e394814a3122082),(477,p 0x175d74c941c89e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t456_ok : checkTreeNode 12 85 5 [1,0,4,2,0,0,3,0,0,0,0] [] [] t456 = true := by
  decide +kernel
def t455 : CertTree := (.dual 10003 [(1429,p 0x175d75c941c89e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t455_ok : checkTreeNode 12 85 5 [1,4,0,2,0,0,3,0,0,0,0] [] [] t455 = true := by
  decide +kernel
def t454 : CertTree := (.dual 48 [(2,p 0x2ebaeb9683934472906962882),(1,p 0x2ebaeb9283913c62905922082),(2,p 0x2ebaeb9083913c62904922082),(3,p 0x2ebae890838f34529038e1882),(1,p 0x172d4a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t454_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,3,0,0,0,0] [4] [] t454 = true := by
  decide +kernel
def t85 : CertTree := (.branch false t454 [(1,t455),(2,t456),(4,t457),(5,t458),(7,t459),(8,t460),(9,t461),(10,t462)])
theorem t85_ok : checkTreeNode 12 85 4 [1,0,0,2,0,0,3,0,0,0,0] [] [] t85 = true := by
  dsimp only [t85, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t454_ok,t455_ok,t456_ok,t457_ok,t458_ok,t459_ok,t460_ok,t461_ok,t462_ok]
  decide +kernel
end Pure12L85
