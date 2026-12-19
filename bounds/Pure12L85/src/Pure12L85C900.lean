import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210039 : CertTree := (.conflictDup 1 4 8 11)
theorem t210039_ok : checkTreeNode 12 85 16 [3,1,10,12,9,7,13,5,15,6,2] [] [] t210039 = true := by
  decide +kernel
def t210038 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210038_ok : checkTreeNode 12 85 16 [3,1,10,12,9,7,13,5,0,6,2] [15] [] t210038 = true := by
  decide +kernel
def t210037 : CertTree := (.conflictDup 1 4 8 11)
theorem t210037_ok : checkTreeNode 12 85 16 [3,1,12,10,7,11,9,5,15,6,2] [] [] t210037 = true := by
  decide +kernel
def t210036 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210036_ok : checkTreeNode 12 85 16 [3,1,12,10,7,11,9,5,0,6,2] [15] [] t210036 = true := by
  decide +kernel
def t210035 : CertTree := (.conflictDup 2 4 8 11)
theorem t210035_ok : checkTreeNode 12 85 16 [3,1,10,13,7,9,12,5,15,6,2] [] [] t210035 = true := by
  decide +kernel
def t210034 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210034_ok : checkTreeNode 12 85 16 [3,1,10,13,7,9,12,5,0,6,2] [15] [] t210034 = true := by
  decide +kernel
def t207428 : CertTree := (.branch false t210038 [(8,t210039)])
theorem t207428_ok : checkTreeNode 12 85 15 [3,1,10,12,9,7,13,5,0,6,2] [] [] t207428 = true := by
  dsimp only [t207428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210038_ok,t210039_ok]
  decide +kernel
def t207427 : CertTree := (.branch false t210036 [(8,t210037)])
theorem t207427_ok : checkTreeNode 12 85 15 [3,1,12,10,7,11,9,5,0,6,2] [] [] t207427 = true := by
  dsimp only [t207427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210036_ok,t210037_ok]
  decide +kernel
def t207426 : CertTree := (.branch false t210034 [(8,t210035)])
theorem t207426_ok : checkTreeNode 12 85 15 [3,1,10,13,7,9,12,5,0,6,2] [] [] t207426 = true := by
  dsimp only [t207426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210034_ok,t210035_ok]
  decide +kernel
def t200191 : CertTree := (.conflictDup 2 4 8 11)
theorem t200191_ok : checkTreeNode 12 85 14 [3,1,11,10,9,7,0,5,13,6,2] [] [] t200191 = true := by
  decide +kernel
def t200190 : CertTree := (.conflictDup 0 4 5 8)
theorem t200190_ok : checkTreeNode 12 85 14 [3,1,11,10,9,7,13,5,0,6,2] [] [] t200190 = true := by
  decide +kernel
def t200189 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200189_ok : checkTreeNode 12 85 14 [3,1,11,10,9,7,0,5,0,6,2] [13] [] t200189 = true := by
  decide +kernel
def t200188 : CertTree := (.conflictDup 5 7 8 11)
theorem t200188_ok : checkTreeNode 12 85 14 [3,1,10,0,9,7,13,5,12,6,2] [] [] t200188 = true := by
  decide +kernel
def t200187 : CertTree := (.conflictDup 2 4 7 10)
theorem t200187_ok : checkTreeNode 12 85 14 [3,1,10,13,9,7,0,5,12,6,2] [] [] t200187 = true := by
  decide +kernel
def t200186 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t200186_ok : checkTreeNode 12 85 14 [3,1,10,0,9,7,0,5,12,6,2] [13] [] t200186 = true := by
  decide +kernel
def t200185 : CertTree := (.conflictDup 5 7 8 10)
theorem t200185_ok : checkTreeNode 12 85 14 [3,1,10,0,9,7,12,5,13,6,2] [] [] t200185 = true := by
  decide +kernel
def t200184 : CertTree := (.conflictDup 1 4 5 8)
theorem t200184_ok : checkTreeNode 12 85 14 [3,1,10,13,9,7,12,5,0,6,2] [] [] t200184 = true := by
  decide +kernel
def t200183 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200183_ok : checkTreeNode 12 85 14 [3,1,10,0,9,7,12,5,0,6,2] [13] [] t200183 = true := by
  decide +kernel
def t200182 : CertTree := (.conflictDup 3 5 8 11)
theorem t200182_ok : checkTreeNode 12 85 14 [3,1,10,12,9,7,0,5,13,6,2] [] [] t200182 = true := by
  decide +kernel
def t200181 : CertTree := (.advance 0 3 t207428)
theorem t200181_ok : checkTreeNode 12 85 14 [3,1,10,12,9,7,13,5,0,6,2] [] [] t200181 = true := by
  dsimp only [t200181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207428_ok]
  decide +kernel
def t200180 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200180_ok : checkTreeNode 12 85 14 [3,1,10,12,9,7,0,5,0,6,2] [13] [] t200180 = true := by
  decide +kernel
def t200179 : CertTree := (.conflictDup 1 4 8 11)
theorem t200179_ok : checkTreeNode 12 85 14 [3,1,11,9,10,7,0,5,13,6,2] [] [] t200179 = true := by
  decide +kernel
def t200178 : CertTree := (.conflictDup 2 4 5 7)
theorem t200178_ok : checkTreeNode 12 85 14 [3,1,11,9,10,7,13,5,0,6,2] [] [] t200178 = true := by
  decide +kernel
def t200177 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200177_ok : checkTreeNode 12 85 14 [3,1,11,9,10,7,0,5,0,6,2] [13] [] t200177 = true := by
  decide +kernel
def t200176 : CertTree := (.conflictDup 5 7 8 10)
theorem t200176_ok : checkTreeNode 12 85 14 [3,1,11,0,7,10,9,5,13,6,2] [] [] t200176 = true := by
  decide +kernel
def t200175 : CertTree := (.conflictDup 2 4 5 8)
theorem t200175_ok : checkTreeNode 12 85 14 [3,1,11,13,7,10,9,5,0,6,2] [] [] t200175 = true := by
  decide +kernel
def t200174 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200174_ok : checkTreeNode 12 85 14 [3,1,11,0,7,10,9,5,0,6,2] [13] [] t200174 = true := by
  decide +kernel
def t200173 : CertTree := (.advance 6 8 t207427)
theorem t200173_ok : checkTreeNode 12 85 14 [3,1,12,10,7,11,9,5,0,6,2] [] [] t200173 = true := by
  dsimp only [t200173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207427_ok]
  decide +kernel
def t200172 : CertTree := (.conflictDup 2 4 8 11)
theorem t200172_ok : checkTreeNode 12 85 14 [3,1,11,10,7,0,9,5,13,6,2] [] [] t200172 = true := by
  decide +kernel
def t200171 : CertTree := (.conflictDup 1 4 5 7)
theorem t200171_ok : checkTreeNode 12 85 14 [3,1,11,10,7,13,9,5,0,6,2] [] [] t200171 = true := by
  decide +kernel
def t200170 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200170_ok : checkTreeNode 12 85 14 [3,1,11,10,7,0,9,5,0,6,2] [13] [] t200170 = true := by
  decide +kernel
def t200169 : CertTree := (.conflictDup 2 4 8 11)
theorem t200169_ok : checkTreeNode 12 85 14 [3,1,11,10,7,9,0,5,13,6,2] [] [] t200169 = true := by
  decide +kernel
def t200168 : CertTree := (.conflictDup 1 4 5 7)
theorem t200168_ok : checkTreeNode 12 85 14 [3,1,11,10,7,9,13,5,0,6,2] [] [] t200168 = true := by
  decide +kernel
def t200167 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200167_ok : checkTreeNode 12 85 14 [3,1,11,10,7,9,0,5,0,6,2] [13] [] t200167 = true := by
  decide +kernel
def t200166 : CertTree := (.conflictDup 6 8 8 10)
theorem t200166_ok : checkTreeNode 12 85 14 [3,1,10,0,7,9,13,5,12,6,2] [] [] t200166 = true := by
  decide +kernel
def t200165 : CertTree := (.conflictDup 3 5 8 11)
theorem t200165_ok : checkTreeNode 12 85 14 [3,1,10,13,7,9,0,5,12,6,2] [] [] t200165 = true := by
  decide +kernel
def t200164 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t200164_ok : checkTreeNode 12 85 14 [3,1,10,0,7,9,0,5,12,6,2] [13] [] t200164 = true := by
  decide +kernel
def t200163 : CertTree := (.conflictDup 5 7 8 11)
theorem t200163_ok : checkTreeNode 12 85 14 [3,1,10,0,7,9,12,5,13,6,2] [] [] t200163 = true := by
  decide +kernel
def t200162 : CertTree := (.advance 0 3 t207426)
theorem t200162_ok : checkTreeNode 12 85 14 [3,1,10,13,7,9,12,5,0,6,2] [] [] t200162 = true := by
  dsimp only [t200162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207426_ok]
  decide +kernel
def t200161 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200161_ok : checkTreeNode 12 85 14 [3,1,10,0,7,9,12,5,0,6,2] [13] [] t200161 = true := by
  decide +kernel
def t200160 : CertTree := (.conflictDup 3 5 8 10)
theorem t200160_ok : checkTreeNode 12 85 14 [3,1,10,12,7,9,0,5,13,6,2] [] [] t200160 = true := by
  decide +kernel
def t200159 : CertTree := (.conflictDup 2 4 5 7)
theorem t200159_ok : checkTreeNode 12 85 14 [3,1,10,12,7,9,13,5,0,6,2] [] [] t200159 = true := by
  decide +kernel
def t200158 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200158_ok : checkTreeNode 12 85 14 [3,1,10,12,7,9,0,5,0,6,2] [13] [] t200158 = true := by
  decide +kernel
def t200157 : CertTree := (.conflictDup 1 4 8 10)
theorem t200157_ok : checkTreeNode 12 85 14 [3,1,11,7,10,0,9,5,13,6,2] [] [] t200157 = true := by
  decide +kernel
def t200156 : CertTree := (.conflictDup 0 4 5 7)
theorem t200156_ok : checkTreeNode 12 85 14 [3,1,11,7,10,13,9,5,0,6,2] [] [] t200156 = true := by
  decide +kernel
def t200155 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200155_ok : checkTreeNode 12 85 14 [3,1,11,7,10,0,9,5,0,6,2] [13] [] t200155 = true := by
  decide +kernel
def t183280 : CertTree := (.conflictDup 6 8 8 11)
theorem t183280_ok : checkTreeNode 12 85 13 [3,1,0,10,11,7,12,5,9,6,2] [] [] t183280 = true := by
  decide +kernel
def t183279 : CertTree := (.conflictDup 2 4 7 11)
theorem t183279_ok : checkTreeNode 12 85 13 [3,1,12,10,11,7,0,5,9,6,2] [] [] t183279 = true := by
  decide +kernel
def t183278 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183278_ok : checkTreeNode 12 85 13 [3,1,0,10,11,7,0,5,9,6,2] [12] [] t183278 = true := by
  decide +kernel
def t183277 : CertTree := (.conflictDup 3 5 8 11)
theorem t183277_ok : checkTreeNode 12 85 13 [3,1,0,11,9,7,10,5,12,6,2] [] [] t183277 = true := by
  decide +kernel
def t183276 : CertTree := (.conflictDup 0 3 4 6)
theorem t183276_ok : checkTreeNode 12 85 13 [3,1,12,11,9,7,10,5,0,6,2] [] [] t183276 = true := by
  decide +kernel
def t183275 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183275_ok : checkTreeNode 12 85 13 [3,1,0,11,9,7,10,5,0,6,2] [12] [] t183275 = true := by
  decide +kernel
def t183274 : CertTree := (.branch false t200189 [(6,t200190),(8,t200191)])
theorem t183274_ok : checkTreeNode 12 85 13 [3,1,11,10,9,7,0,5,0,6,2] [] [] t183274 = true := by
  dsimp only [t183274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200189_ok,t200190_ok,t200191_ok]
  decide +kernel
def t183273 : CertTree := (.branch false t200186 [(3,t200187),(6,t200188)])
theorem t183273_ok : checkTreeNode 12 85 13 [3,1,10,0,9,7,0,5,12,6,2] [] [] t183273 = true := by
  dsimp only [t183273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200186_ok,t200187_ok,t200188_ok]
  decide +kernel
def t183272 : CertTree := (.branch false t200183 [(3,t200184),(8,t200185)])
theorem t183272_ok : checkTreeNode 12 85 13 [3,1,10,0,9,7,12,5,0,6,2] [] [] t183272 = true := by
  dsimp only [t183272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200183_ok,t200184_ok,t200185_ok]
  decide +kernel
def t183271 : CertTree := (.branch false t200180 [(6,t200181),(8,t200182)])
theorem t183271_ok : checkTreeNode 12 85 13 [3,1,10,12,9,7,0,5,0,6,2] [] [] t183271 = true := by
  dsimp only [t183271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200180_ok,t200181_ok,t200182_ok]
  decide +kernel
def t183270 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t183270_ok : checkTreeNode 12 85 13 [3,1,10,0,9,7,0,5,0,6,2] [12] [] t183270 = true := by
  decide +kernel
def t183269 : CertTree := (.conflictDup 3 5 8 11)
theorem t183269_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,10,5,12,6,2] [] [] t183269 = true := by
  decide +kernel
def t183268 : CertTree := (.conflictDup 1 4 5 8)
theorem t183268_ok : checkTreeNode 12 85 13 [3,1,12,9,11,7,10,5,0,6,2] [] [] t183268 = true := by
  decide +kernel
def t183267 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183267_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,10,5,0,6,2] [12] [] t183267 = true := by
  decide +kernel
def t183266 : CertTree := (.conflictDup 5 7 8 10)
theorem t183266_ok : checkTreeNode 12 85 13 [3,1,0,9,10,7,11,5,12,6,2] [] [] t183266 = true := by
  decide +kernel
def t183265 : CertTree := (.conflictDup 0 3 6 8)
theorem t183265_ok : checkTreeNode 12 85 13 [3,1,12,9,10,7,11,5,0,6,2] [] [] t183265 = true := by
  decide +kernel
def t183264 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183264_ok : checkTreeNode 12 85 13 [3,1,0,9,10,7,11,5,0,6,2] [12] [] t183264 = true := by
  decide +kernel
def t183263 : CertTree := (.branch false t200177 [(6,t200178),(8,t200179)])
theorem t183263_ok : checkTreeNode 12 85 13 [3,1,11,9,10,7,0,5,0,6,2] [] [] t183263 = true := by
  dsimp only [t183263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200177_ok,t200178_ok,t200179_ok]
  decide +kernel
def t183262 : CertTree := (.conflictDup 1 4 8 11)
theorem t183262_ok : checkTreeNode 12 85 13 [3,1,10,9,0,7,0,5,12,6,2] [] [] t183262 = true := by
  decide +kernel
def t183261 : CertTree := (.conflictDup 2 4 5 7)
theorem t183261_ok : checkTreeNode 12 85 13 [3,1,10,9,0,7,12,5,0,6,2] [] [] t183261 = true := by
  decide +kernel
def t183260 : CertTree := (.conflictDup 2 4 4 6)
theorem t183260_ok : checkTreeNode 12 85 13 [3,1,10,9,12,7,0,5,0,6,2] [] [] t183260 = true := by
  decide +kernel
def t183259 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t183259_ok : checkTreeNode 12 85 13 [3,1,10,9,0,7,0,5,0,6,2] [12] [] t183259 = true := by
  decide +kernel
def t183258 : CertTree := (.conflictDup 3 5 8 10)
theorem t183258_ok : checkTreeNode 12 85 13 [3,1,0,11,7,10,9,5,12,6,2] [] [] t183258 = true := by
  decide +kernel
def t183257 : CertTree := (.conflictDup 1 4 5 8)
theorem t183257_ok : checkTreeNode 12 85 13 [3,1,12,11,7,10,9,5,0,6,2] [] [] t183257 = true := by
  decide +kernel
def t183256 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183256_ok : checkTreeNode 12 85 13 [3,1,0,11,7,10,9,5,0,6,2] [12] [] t183256 = true := by
  decide +kernel
def t183255 : CertTree := (.branch false t200174 [(3,t200175),(8,t200176)])
theorem t183255_ok : checkTreeNode 12 85 13 [3,1,11,0,7,10,9,5,0,6,2] [] [] t183255 = true := by
  dsimp only [t183255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200174_ok,t200175_ok,t200176_ok]
  decide +kernel
def t183254 : CertTree := (.conflictDup 5 7 8 11)
theorem t183254_ok : checkTreeNode 12 85 13 [3,1,0,10,7,11,9,5,12,6,2] [] [] t183254 = true := by
  decide +kernel
def t183253 : CertTree := (.advance 1 3 t200173)
theorem t183253_ok : checkTreeNode 12 85 13 [3,1,12,10,7,11,9,5,0,6,2] [] [] t183253 = true := by
  dsimp only [t183253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200173_ok]
  decide +kernel
def t183252 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183252_ok : checkTreeNode 12 85 13 [3,1,0,10,7,11,9,5,0,6,2] [12] [] t183252 = true := by
  decide +kernel
def t183251 : CertTree := (.branch false t200170 [(5,t200171),(8,t200172)])
theorem t183251_ok : checkTreeNode 12 85 13 [3,1,11,10,7,0,9,5,0,6,2] [] [] t183251 = true := by
  dsimp only [t183251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200170_ok,t200171_ok,t200172_ok]
  decide +kernel
def t183250 : CertTree := (.conflictDup 3 5 8 10)
theorem t183250_ok : checkTreeNode 12 85 13 [3,1,0,11,7,9,10,5,12,6,2] [] [] t183250 = true := by
  decide +kernel
def t183249 : CertTree := (.conflictDup 1 4 5 8)
theorem t183249_ok : checkTreeNode 12 85 13 [3,1,12,11,7,9,10,5,0,6,2] [] [] t183249 = true := by
  decide +kernel
def t183248 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183248_ok : checkTreeNode 12 85 13 [3,1,0,11,7,9,10,5,0,6,2] [12] [] t183248 = true := by
  decide +kernel
def t183247 : CertTree := (.branch false t200167 [(6,t200168),(8,t200169)])
theorem t183247_ok : checkTreeNode 12 85 13 [3,1,11,10,7,9,0,5,0,6,2] [] [] t183247 = true := by
  dsimp only [t183247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200167_ok,t200168_ok,t200169_ok]
  decide +kernel
def t183246 : CertTree := (.branch false t200164 [(3,t200165),(6,t200166)])
theorem t183246_ok : checkTreeNode 12 85 13 [3,1,10,0,7,9,0,5,12,6,2] [] [] t183246 = true := by
  dsimp only [t183246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200164_ok,t200165_ok,t200166_ok]
  decide +kernel
def t183245 : CertTree := (.branch false t200161 [(3,t200162),(8,t200163)])
theorem t183245_ok : checkTreeNode 12 85 13 [3,1,10,0,7,9,12,5,0,6,2] [] [] t183245 = true := by
  dsimp only [t183245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200161_ok,t200162_ok,t200163_ok]
  decide +kernel
def t183244 : CertTree := (.branch false t200158 [(6,t200159),(8,t200160)])
theorem t183244_ok : checkTreeNode 12 85 13 [3,1,10,12,7,9,0,5,0,6,2] [] [] t183244 = true := by
  dsimp only [t183244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200158_ok,t200159_ok,t200160_ok]
  decide +kernel
def t183243 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t183243_ok : checkTreeNode 12 85 13 [3,1,10,0,7,9,0,5,0,6,2] [12] [] t183243 = true := by
  decide +kernel
def t183242 : CertTree := (.conflictDup 4 6 8 10)
theorem t183242_ok : checkTreeNode 12 85 13 [3,1,0,9,7,11,10,5,12,6,2] [] [] t183242 = true := by
  decide +kernel
def t183241 : CertTree := (.conflictDup 2 4 5 7)
theorem t183241_ok : checkTreeNode 12 85 13 [3,1,12,9,7,11,10,5,0,6,2] [] [] t183241 = true := by
  decide +kernel
def t183240 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183240_ok : checkTreeNode 12 85 13 [3,1,0,9,7,11,10,5,0,6,2] [12] [] t183240 = true := by
  decide +kernel
def t183239 : CertTree := (.conflictDup 3 5 8 10)
theorem t183239_ok : checkTreeNode 12 85 13 [3,1,0,7,11,10,9,5,12,6,2] [] [] t183239 = true := by
  decide +kernel
def t183238 : CertTree := (.conflictDup 2 4 5 7)
theorem t183238_ok : checkTreeNode 12 85 13 [3,1,12,7,11,10,9,5,0,6,2] [] [] t183238 = true := by
  decide +kernel
def t183237 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183237_ok : checkTreeNode 12 85 13 [3,1,0,7,11,10,9,5,0,6,2] [12] [] t183237 = true := by
  decide +kernel
def t183236 : CertTree := (.conflictDup 5 7 8 11)
theorem t183236_ok : checkTreeNode 12 85 13 [3,1,0,7,10,11,9,5,12,6,2] [] [] t183236 = true := by
  decide +kernel
def t183235 : CertTree := (.conflictDup 1 4 5 7)
theorem t183235_ok : checkTreeNode 12 85 13 [3,1,12,7,10,11,9,5,0,6,2] [] [] t183235 = true := by
  decide +kernel
def t183234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183234_ok : checkTreeNode 12 85 13 [3,1,0,7,10,11,9,5,0,6,2] [12] [] t183234 = true := by
  decide +kernel
def t183233 : CertTree := (.branch false t200155 [(5,t200156),(8,t200157)])
theorem t183233_ok : checkTreeNode 12 85 13 [3,1,11,7,10,0,9,5,0,6,2] [] [] t183233 = true := by
  dsimp only [t183233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200155_ok,t200156_ok,t200157_ok]
  decide +kernel
def t183232 : CertTree := (.conflictDup 4 6 8 11)
theorem t183232_ok : checkTreeNode 12 85 13 [3,1,0,7,11,9,10,5,12,6,2] [] [] t183232 = true := by
  decide +kernel
def t183231 : CertTree := (.conflictDup 2 4 5 7)
theorem t183231_ok : checkTreeNode 12 85 13 [3,1,12,7,11,9,10,5,0,6,2] [] [] t183231 = true := by
  decide +kernel
def t183230 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183230_ok : checkTreeNode 12 85 13 [3,1,0,7,11,9,10,5,0,6,2] [12] [] t183230 = true := by
  decide +kernel
def t183229 : CertTree := (.conflictDup 5 7 8 11)
theorem t183229_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,11,5,12,6,2] [] [] t183229 = true := by
  decide +kernel
def t183228 : CertTree := (.conflictDup 0 3 6 8)
theorem t183228_ok : checkTreeNode 12 85 13 [3,1,12,7,10,9,11,5,0,6,2] [] [] t183228 = true := by
  decide +kernel
def t183227 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183227_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,11,5,0,6,2] [12] [] t183227 = true := by
  decide +kernel
def t183226 : CertTree := (.conflictDup 4 6 8 11)
theorem t183226_ok : checkTreeNode 12 85 13 [3,1,0,7,9,11,10,5,12,6,2] [] [] t183226 = true := by
  decide +kernel
def t183225 : CertTree := (.conflictDup 1 4 4 6)
theorem t183225_ok : checkTreeNode 12 85 13 [3,1,12,7,9,11,10,5,0,6,2] [] [] t183225 = true := by
  decide +kernel
def t183224 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183224_ok : checkTreeNode 12 85 13 [3,1,0,7,9,11,10,5,0,6,2] [12] [] t183224 = true := by
  decide +kernel
def t183067 : CertTree := (.conflictDup 4 6 7 9)
theorem t183067_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,5,12,7,6,2] [] [] t183067 = true := by
  decide +kernel
def t183066 : CertTree := (.conflictDup 1 3 8 10)
theorem t183066_ok : checkTreeNode 12 85 13 [3,1,12,11,10,9,5,0,7,6,2] [] [] t183066 = true := by
  decide +kernel
def t183065 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183065_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,5,0,7,6,2] [12] [] t183065 = true := by
  decide +kernel
def t183064 : CertTree := (.conflictDup 4 7 7 10)
theorem t183064_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,5,12,7,6,2] [] [] t183064 = true := by
  decide +kernel
def t183063 : CertTree := (.conflictDup 1 3 8 10)
theorem t183063_ok : checkTreeNode 12 85 13 [3,1,12,10,11,9,5,0,7,6,2] [] [] t183063 = true := by
  decide +kernel
def t183062 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183062_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,5,0,7,6,2] [12] [] t183062 = true := by
  decide +kernel
def t183061 : CertTree := (.conflictDup 4 7 7 11)
theorem t183061_ok : checkTreeNode 12 85 13 [3,1,0,10,9,12,5,11,7,6,2] [] [] t183061 = true := by
  decide +kernel
def t183060 : CertTree := (.conflictDup 1 3 8 10)
theorem t183060_ok : checkTreeNode 12 85 13 [3,1,12,10,9,0,5,11,7,6,2] [] [] t183060 = true := by
  decide +kernel
def t183059 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183059_ok : checkTreeNode 12 85 13 [3,1,0,10,9,0,5,11,7,6,2] [12] [] t183059 = true := by
  decide +kernel
def t183058 : CertTree := (.conflictDup 4 7 7 10)
theorem t183058_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,5,12,7,6,2] [] [] t183058 = true := by
  decide +kernel
def t183057 : CertTree := (.conflictDup 1 3 8 10)
theorem t183057_ok : checkTreeNode 12 85 13 [3,1,12,10,9,11,5,0,7,6,2] [] [] t183057 = true := by
  decide +kernel
def t183056 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183056_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,5,0,7,6,2] [12] [] t183056 = true := by
  decide +kernel
def t183055 : CertTree := (.conflictDup 3 6 6 11)
theorem t183055_ok : checkTreeNode 12 85 13 [3,1,0,9,10,12,5,11,7,6,2] [] [] t183055 = true := by
  decide +kernel
def t183054 : CertTree := (.conflictDup 1 3 8 10)
theorem t183054_ok : checkTreeNode 12 85 13 [3,1,12,9,10,0,5,11,7,6,2] [] [] t183054 = true := by
  decide +kernel
def t183053 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183053_ok : checkTreeNode 12 85 13 [3,1,0,9,10,0,5,11,7,6,2] [12] [] t183053 = true := by
  decide +kernel
def t183052 : CertTree := (.conflictDup 3 5 7 9)
theorem t183052_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,5,12,7,6,2] [] [] t183052 = true := by
  decide +kernel
def t183051 : CertTree := (.conflictDup 1 3 8 10)
theorem t183051_ok : checkTreeNode 12 85 13 [3,1,12,9,10,11,5,0,7,6,2] [] [] t183051 = true := by
  decide +kernel
def t183050 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183050_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,5,0,7,6,2] [12] [] t183050 = true := by
  decide +kernel
def t153272 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t153272_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,11,5,9,6,2] [] [] t153272 = true := by
  decide +kernel
def t153271 : CertTree := (.branch false t183278 [(2,t183279),(6,t183280)])
theorem t153271_ok : checkTreeNode 12 85 12 [3,1,0,10,11,7,0,5,9,6,2] [] [] t153271 = true := by
  dsimp only [t153271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183278_ok,t183279_ok,t183280_ok]
  decide +kernel
def t153270 : CertTree := (.conflictDup 0 3 8 10)
theorem t153270_ok : checkTreeNode 12 85 12 [3,1,11,10,0,7,0,5,9,6,2] [] [] t153270 = true := by
  decide +kernel
def t153269 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153269_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,0,5,9,6,2] [11] [] t153269 = true := by
  decide +kernel
def t153268 : CertTree := (.conflictDup 4 6 8 10)
theorem t153268_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,9,5,11,6,2] [] [] t153268 = true := by
  decide +kernel
def t153267 : CertTree := (.conflictDup 3 5 5 8)
theorem t153267_ok : checkTreeNode 12 85 12 [3,1,0,11,10,7,9,5,0,6,2] [] [] t153267 = true := by
  decide +kernel
def t153266 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t153266_ok : checkTreeNode 12 85 12 [3,1,11,0,10,7,9,5,0,6,2] [] [] t153266 = true := by
  decide +kernel
def t153265 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153265_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,9,5,0,6,2] [11] [] t153265 = true := by
  decide +kernel
def t153264 : CertTree := (.conflictDup 5 7 7 9)
theorem t153264_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,9,5,11,6,2] [] [] t153264 = true := by
  decide +kernel
def t153263 : CertTree := (.conflictDup 3 5 5 8)
theorem t153263_ok : checkTreeNode 12 85 12 [3,1,0,10,11,7,9,5,0,6,2] [] [] t153263 = true := by
  decide +kernel
def t153262 : CertTree := (.conflictDup 2 4 5 8)
theorem t153262_ok : checkTreeNode 12 85 12 [3,1,11,10,0,7,9,5,0,6,2] [] [] t153262 = true := by
  decide +kernel
def t153261 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153261_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,9,5,0,6,2] [11] [] t153261 = true := by
  decide +kernel
def t153260 : CertTree := (.conflictDup 5 7 8 10)
theorem t153260_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,10,5,11,6,2] [] [] t153260 = true := by
  decide +kernel
def t153259 : CertTree := (.branch false t183275 [(2,t183276),(8,t183277)])
theorem t153259_ok : checkTreeNode 12 85 12 [3,1,0,11,9,7,10,5,0,6,2] [] [] t153259 = true := by
  dsimp only [t153259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183275_ok,t183276_ok,t183277_ok]
  decide +kernel
def t153258 : CertTree := (.conflictDup 0 3 6 8)
theorem t153258_ok : checkTreeNode 12 85 12 [3,1,11,0,9,7,10,5,0,6,2] [] [] t153258 = true := by
  decide +kernel
def t153257 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153257_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,10,5,0,6,2] [11] [] t153257 = true := by
  decide +kernel
def t153256 : CertTree := (.conflictDup 3 5 8 11)
theorem t153256_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,0,5,11,6,2] [] [] t153256 = true := by
  decide +kernel
def t153255 : CertTree := (.conflictDup 4 6 6 8)
theorem t153255_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,11,5,0,6,2] [] [] t153255 = true := by
  decide +kernel
def t153254 : CertTree := (.advance 1 3 t183274)
theorem t153254_ok : checkTreeNode 12 85 12 [3,1,11,10,9,7,0,5,0,6,2] [] [] t153254 = true := by
  dsimp only [t153254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183274_ok]
  decide +kernel
def t153253 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153253_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,0,5,0,6,2] [11] [] t153253 = true := by
  decide +kernel
def t153252 : CertTree := (.branch false t183270 [(3,t183271),(6,t183272),(8,t183273)])
theorem t153252_ok : checkTreeNode 12 85 12 [3,1,10,0,9,7,0,5,0,6,2] [] [] t153252 = true := by
  dsimp only [t153252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183270_ok,t183271_ok,t183272_ok,t183273_ok]
  decide +kernel
def t153251 : CertTree := (.conflictDup 5 7 8 11)
theorem t153251_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,11,5,10,6,2] [] [] t153251 = true := by
  decide +kernel
def t153250 : CertTree := (.conflictDup 4 6 8 11)
theorem t153250_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,0,5,10,6,2] [] [] t153250 = true := by
  decide +kernel
def t153249 : CertTree := (.conflictDup 1 4 7 10)
theorem t153249_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,0,5,10,6,2] [] [] t153249 = true := by
  decide +kernel
def t153248 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153248_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,0,5,10,6,2] [11] [] t153248 = true := by
  decide +kernel
def t153247 : CertTree := (.conflictDup 5 7 8 10)
theorem t153247_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,10,5,11,6,2] [] [] t153247 = true := by
  decide +kernel
def t153246 : CertTree := (.branch false t183267 [(2,t183268),(8,t183269)])
theorem t153246_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,10,5,0,6,2] [] [] t153246 = true := by
  dsimp only [t153246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183267_ok,t183268_ok,t183269_ok]
  decide +kernel
def t153245 : CertTree := (.conflictDup 0 3 6 8)
theorem t153245_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,10,5,0,6,2] [] [] t153245 = true := by
  decide +kernel
def t153244 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153244_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,10,5,0,6,2] [11] [] t153244 = true := by
  decide +kernel
def t153243 : CertTree := (.conflictDup 3 5 8 11)
theorem t153243_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,0,5,11,6,2] [] [] t153243 = true := by
  decide +kernel
def t153242 : CertTree := (.branch false t183264 [(2,t183265),(8,t183266)])
theorem t153242_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,11,5,0,6,2] [] [] t153242 = true := by
  dsimp only [t153242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183264_ok,t183265_ok,t183266_ok]
  decide +kernel
def t153241 : CertTree := (.advance 1 3 t183263)
theorem t153241_ok : checkTreeNode 12 85 12 [3,1,11,9,10,7,0,5,0,6,2] [] [] t153241 = true := by
  dsimp only [t153241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183263_ok]
  decide +kernel
def t153240 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153240_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,0,5,0,6,2] [11] [] t153240 = true := by
  decide +kernel
def t153239 : CertTree := (.branch false t183259 [(4,t183260),(6,t183261),(8,t183262)])
theorem t153239_ok : checkTreeNode 12 85 12 [3,1,10,9,0,7,0,5,0,6,2] [] [] t153239 = true := by
  dsimp only [t153239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183259_ok,t183260_ok,t183261_ok,t183262_ok]
  decide +kernel
def t153238 : CertTree := (.conflictDup 4 6 8 11)
theorem t153238_ok : checkTreeNode 12 85 12 [3,1,0,0,7,11,9,5,10,6,2] [] [] t153238 = true := by
  decide +kernel
def t153237 : CertTree := (.conflictDup 3 5 8 11)
theorem t153237_ok : checkTreeNode 12 85 12 [3,1,0,11,7,0,9,5,10,6,2] [] [] t153237 = true := by
  decide +kernel
def t153236 : CertTree := (.conflictDup 0 3 7 9)
theorem t153236_ok : checkTreeNode 12 85 12 [3,1,11,0,7,0,9,5,10,6,2] [] [] t153236 = true := by
  decide +kernel
def t153235 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t153235_ok : checkTreeNode 12 85 12 [3,1,0,0,7,0,9,5,10,6,2] [11] [] t153235 = true := by
  decide +kernel
def t153234 : CertTree := (.conflictDup 5 7 8 11)
theorem t153234_ok : checkTreeNode 12 85 12 [3,1,0,0,7,10,9,5,11,6,2] [] [] t153234 = true := by
  decide +kernel
def t153233 : CertTree := (.branch false t183256 [(2,t183257),(8,t183258)])
theorem t153233_ok : checkTreeNode 12 85 12 [3,1,0,11,7,10,9,5,0,6,2] [] [] t153233 = true := by
  dsimp only [t153233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183256_ok,t183257_ok,t183258_ok]
  decide +kernel
def t153232 : CertTree := (.advance 1 3 t183255)
theorem t153232_ok : checkTreeNode 12 85 12 [3,1,11,0,7,10,9,5,0,6,2] [] [] t153232 = true := by
  dsimp only [t153232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183255_ok]
  decide +kernel
def t153231 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153231_ok : checkTreeNode 12 85 12 [3,1,0,0,7,10,9,5,0,6,2] [11] [] t153231 = true := by
  decide +kernel
def t153230 : CertTree := (.conflictDup 3 5 8 10)
theorem t153230_ok : checkTreeNode 12 85 12 [3,1,0,10,7,0,9,5,11,6,2] [] [] t153230 = true := by
  decide +kernel
def t153229 : CertTree := (.branch false t183252 [(2,t183253),(8,t183254)])
theorem t153229_ok : checkTreeNode 12 85 12 [3,1,0,10,7,11,9,5,0,6,2] [] [] t153229 = true := by
  dsimp only [t153229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183252_ok,t183253_ok,t183254_ok]
  decide +kernel
def t153228 : CertTree := (.advance 1 3 t183251)
theorem t153228_ok : checkTreeNode 12 85 12 [3,1,11,10,7,0,9,5,0,6,2] [] [] t153228 = true := by
  dsimp only [t153228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183251_ok]
  decide +kernel
def t153227 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153227_ok : checkTreeNode 12 85 12 [3,1,0,10,7,0,9,5,0,6,2] [11] [] t153227 = true := by
  decide +kernel
def t153226 : CertTree := (.conflictDup 5 7 8 11)
theorem t153226_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,10,5,11,6,2] [] [] t153226 = true := by
  decide +kernel
def t153225 : CertTree := (.branch false t183248 [(2,t183249),(8,t183250)])
theorem t153225_ok : checkTreeNode 12 85 12 [3,1,0,11,7,9,10,5,0,6,2] [] [] t153225 = true := by
  dsimp only [t153225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183248_ok,t183249_ok,t183250_ok]
  decide +kernel
def t153224 : CertTree := (.conflictDup 0 3 6 8)
theorem t153224_ok : checkTreeNode 12 85 12 [3,1,11,0,7,9,10,5,0,6,2] [] [] t153224 = true := by
  decide +kernel
def t153223 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153223_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,10,5,0,6,2] [11] [] t153223 = true := by
  decide +kernel
def t153222 : CertTree := (.conflictDup 3 5 8 10)
theorem t153222_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,0,5,11,6,2] [] [] t153222 = true := by
  decide +kernel
def t153221 : CertTree := (.conflictDup 4 6 6 8)
theorem t153221_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,11,5,0,6,2] [] [] t153221 = true := by
  decide +kernel
def t153220 : CertTree := (.advance 1 3 t183247)
theorem t153220_ok : checkTreeNode 12 85 12 [3,1,11,10,7,9,0,5,0,6,2] [] [] t153220 = true := by
  dsimp only [t153220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183247_ok]
  decide +kernel
def t153219 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153219_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,0,5,0,6,2] [11] [] t153219 = true := by
  decide +kernel
def t153218 : CertTree := (.branch false t183243 [(3,t183244),(6,t183245),(8,t183246)])
theorem t153218_ok : checkTreeNode 12 85 12 [3,1,10,0,7,9,0,5,0,6,2] [] [] t153218 = true := by
  dsimp only [t153218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183243_ok,t183244_ok,t183245_ok,t183246_ok]
  decide +kernel
def t153217 : CertTree := (.conflictDup 3 5 7 9)
theorem t153217_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,10,5,11,6,2] [] [] t153217 = true := by
  decide +kernel
def t153216 : CertTree := (.branch false t183240 [(2,t183241),(8,t183242)])
theorem t153216_ok : checkTreeNode 12 85 12 [3,1,0,9,7,11,10,5,0,6,2] [] [] t153216 = true := by
  dsimp only [t153216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183240_ok,t183241_ok,t183242_ok]
  decide +kernel
def t153215 : CertTree := (.conflictDup 0 3 6 8)
theorem t153215_ok : checkTreeNode 12 85 12 [3,1,11,9,7,0,10,5,0,6,2] [] [] t153215 = true := by
  decide +kernel
def t153214 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153214_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,10,5,0,6,2] [11] [] t153214 = true := by
  decide +kernel
def t153213 : CertTree := (.conflictDup 4 6 8 10)
theorem t153213_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,0,5,11,6,2] [] [] t153213 = true := by
  decide +kernel
def t153212 : CertTree := (.conflictDup 3 5 6 8)
theorem t153212_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,11,5,0,6,2] [] [] t153212 = true := by
  decide +kernel
def t153211 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t153211_ok : checkTreeNode 12 85 12 [3,1,11,9,7,10,0,5,0,6,2] [] [] t153211 = true := by
  decide +kernel
def t153210 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153210_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,0,5,0,6,2] [11] [] t153210 = true := by
  decide +kernel
def t153209 : CertTree := (.conflictDup 5 7 8 11)
theorem t153209_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,9,5,11,6,2] [] [] t153209 = true := by
  decide +kernel
def t153208 : CertTree := (.branch false t183237 [(2,t183238),(8,t183239)])
theorem t153208_ok : checkTreeNode 12 85 12 [3,1,0,7,11,10,9,5,0,6,2] [] [] t153208 = true := by
  dsimp only [t153208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183237_ok,t183238_ok,t183239_ok]
  decide +kernel
def t153207 : CertTree := (.conflictDup 1 4 5 7)
theorem t153207_ok : checkTreeNode 12 85 12 [3,1,11,7,0,10,9,5,0,6,2] [] [] t153207 = true := by
  decide +kernel
def t153206 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153206_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,9,5,0,6,2] [11] [] t153206 = true := by
  decide +kernel
def t153205 : CertTree := (.conflictDup 3 5 8 10)
theorem t153205_ok : checkTreeNode 12 85 12 [3,1,0,7,10,0,9,5,11,6,2] [] [] t153205 = true := by
  decide +kernel
def t153204 : CertTree := (.branch false t183234 [(2,t183235),(8,t183236)])
theorem t153204_ok : checkTreeNode 12 85 12 [3,1,0,7,10,11,9,5,0,6,2] [] [] t153204 = true := by
  dsimp only [t153204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183234_ok,t183235_ok,t183236_ok]
  decide +kernel
def t153203 : CertTree := (.advance 1 3 t183233)
theorem t153203_ok : checkTreeNode 12 85 12 [3,1,11,7,10,0,9,5,0,6,2] [] [] t153203 = true := by
  dsimp only [t153203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183233_ok]
  decide +kernel
def t153202 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153202_ok : checkTreeNode 12 85 12 [3,1,0,7,10,0,9,5,0,6,2] [11] [] t153202 = true := by
  decide +kernel
def t153201 : CertTree := (.conflictDup 6 8 8 10)
theorem t153201_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,11,5,10,6,2] [] [] t153201 = true := by
  decide +kernel
def t153200 : CertTree := (.conflictDup 3 5 8 11)
theorem t153200_ok : checkTreeNode 12 85 12 [3,1,0,7,11,9,0,5,10,6,2] [] [] t153200 = true := by
  decide +kernel
def t153199 : CertTree := (.conflictDup 2 4 8 11)
theorem t153199_ok : checkTreeNode 12 85 12 [3,1,11,7,0,9,0,5,10,6,2] [] [] t153199 = true := by
  decide +kernel
def t153198 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153198_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,0,5,10,6,2] [11] [] t153198 = true := by
  decide +kernel
def t153197 : CertTree := (.conflictDup 5 7 8 11)
theorem t153197_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,10,5,11,6,2] [] [] t153197 = true := by
  decide +kernel
def t153196 : CertTree := (.branch false t183230 [(2,t183231),(8,t183232)])
theorem t153196_ok : checkTreeNode 12 85 12 [3,1,0,7,11,9,10,5,0,6,2] [] [] t153196 = true := by
  dsimp only [t153196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183230_ok,t183231_ok,t183232_ok]
  decide +kernel
def t153195 : CertTree := (.conflictDup 0 3 6 8)
theorem t153195_ok : checkTreeNode 12 85 12 [3,1,11,7,0,9,10,5,0,6,2] [] [] t153195 = true := by
  decide +kernel
def t153194 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153194_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,10,5,0,6,2] [11] [] t153194 = true := by
  decide +kernel
def t153193 : CertTree := (.conflictDup 4 6 8 11)
theorem t153193_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,0,5,11,6,2] [] [] t153193 = true := by
  decide +kernel
def t153192 : CertTree := (.branch false t183227 [(2,t183228),(8,t183229)])
theorem t153192_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,11,5,0,6,2] [] [] t153192 = true := by
  dsimp only [t153192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183227_ok,t183228_ok,t183229_ok]
  decide +kernel
def t153191 : CertTree := (.conflictDup 1 4 4 6)
theorem t153191_ok : checkTreeNode 12 85 12 [3,1,11,7,10,9,0,5,0,6,2] [] [] t153191 = true := by
  decide +kernel
def t153190 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153190_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,0,5,0,6,2] [11] [] t153190 = true := by
  decide +kernel
def t153189 : CertTree := (.conflictDup 3 5 7 9)
theorem t153189_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,10,5,11,6,2] [] [] t153189 = true := by
  decide +kernel
def t153188 : CertTree := (.branch false t183224 [(2,t183225),(8,t183226)])
theorem t153188_ok : checkTreeNode 12 85 12 [3,1,0,7,9,11,10,5,0,6,2] [] [] t153188 = true := by
  dsimp only [t153188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183224_ok,t183225_ok,t183226_ok]
  decide +kernel
def t153187 : CertTree := (.conflictDup 0 3 6 8)
theorem t153187_ok : checkTreeNode 12 85 12 [3,1,11,7,9,0,10,5,0,6,2] [] [] t153187 = true := by
  decide +kernel
def t153186 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153186_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,10,5,0,6,2] [11] [] t153186 = true := by
  decide +kernel
def t153185 : CertTree := (.conflictDup 4 6 8 11)
theorem t153185_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,0,5,11,6,2] [] [] t153185 = true := by
  decide +kernel
def t153184 : CertTree := (.conflictDup 3 5 6 8)
theorem t153184_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,11,5,0,6,2] [] [] t153184 = true := by
  decide +kernel
def t153183 : CertTree := (.conflictDup 1 4 4 6)
theorem t153183_ok : checkTreeNode 12 85 12 [3,1,11,7,9,10,0,5,0,6,2] [] [] t153183 = true := by
  decide +kernel
def t153182 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153182_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,0,5,0,6,2] [11] [] t153182 = true := by
  decide +kernel
def t152960 : CertTree := (.conflictDup 4 7 7 10)
theorem t152960_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,5,11,7,6,2] [] [] t152960 = true := by
  decide +kernel
def t152959 : CertTree := (.branch false t183065 [(2,t183066),(7,t183067)])
theorem t152959_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,5,0,7,6,2] [] [] t152959 = true := by
  dsimp only [t152959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183065_ok,t183066_ok,t183067_ok]
  decide +kernel
def t152958 : CertTree := (.conflictDup 0 3 8 11)
theorem t152958_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,5,0,7,6,2] [] [] t152958 = true := by
  decide +kernel
def t152957 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t152957_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,5,0,7,6,2] [11] [] t152957 = true := by
  decide +kernel
def t152956 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t152956_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,5,11,7,6,2] [] [] t152956 = true := by
  decide +kernel
def t152955 : CertTree := (.branch false t183062 [(2,t183063),(7,t183064)])
theorem t152955_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,5,0,7,6,2] [] [] t152955 = true := by
  dsimp only [t152955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183062_ok,t183063_ok,t183064_ok]
  decide +kernel
def t152954 : CertTree := (.conflictDup 0 3 8 11)
theorem t152954_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,5,0,7,6,2] [] [] t152954 = true := by
  decide +kernel
def t152953 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152953_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,5,0,7,6,2] [11] [] t152953 = true := by
  decide +kernel
def t152952 : CertTree := (.branch false t183059 [(2,t183060),(5,t183061)])
theorem t152952_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,5,11,7,6,2] [] [] t152952 = true := by
  dsimp only [t152952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183059_ok,t183060_ok,t183061_ok]
  decide +kernel
def t152951 : CertTree := (.branch false t183056 [(2,t183057),(7,t183058)])
theorem t152951_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,5,0,7,6,2] [] [] t152951 = true := by
  dsimp only [t152951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183056_ok,t183057_ok,t183058_ok]
  decide +kernel
def t152950 : CertTree := (.conflictDup 0 3 8 11)
theorem t152950_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,5,0,7,6,2] [] [] t152950 = true := by
  decide +kernel
def t152949 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152949_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,5,0,7,6,2] [11] [] t152949 = true := by
  decide +kernel
def t152948 : CertTree := (.branch false t183053 [(2,t183054),(5,t183055)])
theorem t152948_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,5,11,7,6,2] [] [] t152948 = true := by
  dsimp only [t152948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183053_ok,t183054_ok,t183055_ok]
  decide +kernel
def t152947 : CertTree := (.branch false t183050 [(2,t183051),(7,t183052)])
theorem t152947_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,5,0,7,6,2] [] [] t152947 = true := by
  dsimp only [t152947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183050_ok,t183051_ok,t183052_ok]
  decide +kernel
def t152946 : CertTree := (.conflictDup 0 3 8 11)
theorem t152946_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,5,0,7,6,2] [] [] t152946 = true := by
  decide +kernel
def t152945 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152945_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,5,0,7,6,2] [11] [] t152945 = true := by
  decide +kernel
def t113602 : CertTree := (.conflictDup 5 7 8 11)
theorem t113602_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,10,5,9,6,2] [] [] t113602 = true := by
  decide +kernel
def t113601 : CertTree := (.conflictDup 4 6 8 11)
theorem t113601_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,0,5,9,6,2] [] [] t113601 = true := by
  decide +kernel
def t113600 : CertTree := (.branch false t153269 [(2,t153270),(4,t153271),(6,t153272)])
theorem t113600_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,0,5,9,6,2] [] [] t113600 = true := by
  dsimp only [t113600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153269_ok,t153270_ok,t153271_ok,t153272_ok]
  decide +kernel
def t113599 : CertTree := (.conflictDup 0 3 7 9)
theorem t113599_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,0,5,9,6,2] [] [] t113599 = true := by
  decide +kernel
def t113598 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t113598_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,0,5,9,6,2] [10] [] t113598 = true := by
  decide +kernel
def t113597 : CertTree := (.conflictDup 5 7 8 10)
theorem t113597_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,9,5,10,6,2] [] [] t113597 = true := by
  decide +kernel
def t113596 : CertTree := (.branch false t153265 [(2,t153266),(3,t153267),(8,t153268)])
theorem t113596_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,9,5,0,6,2] [] [] t113596 = true := by
  dsimp only [t113596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153265_ok,t153266_ok,t153267_ok,t153268_ok]
  decide +kernel
def t113595 : CertTree := (.branch false t153261 [(2,t153262),(4,t153263),(8,t153264)])
theorem t113595_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,9,5,0,6,2] [] [] t113595 = true := by
  dsimp only [t113595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153261_ok,t153262_ok,t153263_ok,t153264_ok]
  decide +kernel
def t113594 : CertTree := (.conflictDup 0 3 6 8)
theorem t113594_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,9,5,0,6,2] [] [] t113594 = true := by
  decide +kernel
def t113593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113593_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,9,5,0,6,2] [10] [] t113593 = true := by
  decide +kernel
def t113592 : CertTree := (.conflictDup 4 6 8 10)
theorem t113592_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,0,5,10,6,2] [] [] t113592 = true := by
  decide +kernel
def t113591 : CertTree := (.branch false t153257 [(2,t153258),(3,t153259),(8,t153260)])
theorem t113591_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,10,5,0,6,2] [] [] t113591 = true := by
  dsimp only [t113591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153257_ok,t153258_ok,t153259_ok,t153260_ok]
  decide +kernel
def t113590 : CertTree := (.branch false t153253 [(2,t153254),(6,t153255),(8,t153256)])
theorem t113590_ok : checkTreeNode 12 85 11 [3,1,0,10,9,7,0,5,0,6,2] [] [] t113590 = true := by
  dsimp only [t113590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153253_ok,t153254_ok,t153255_ok,t153256_ok]
  decide +kernel
def t113589 : CertTree := (.advance 1 3 t153252)
theorem t113589_ok : checkTreeNode 12 85 11 [3,1,10,0,9,7,0,5,0,6,2] [] [] t113589 = true := by
  dsimp only [t113589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153252_ok]
  decide +kernel
def t113588 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113588_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,0,5,0,6,2] [10] [] t113588 = true := by
  decide +kernel
def t113587 : CertTree := (.branch false t153248 [(2,t153249),(4,t153250),(6,t153251)])
theorem t113587_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,0,5,10,6,2] [] [] t113587 = true := by
  dsimp only [t113587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153248_ok,t153249_ok,t153250_ok,t153251_ok]
  decide +kernel
def t113586 : CertTree := (.branch false t153244 [(2,t153245),(4,t153246),(8,t153247)])
theorem t113586_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,10,5,0,6,2] [] [] t113586 = true := by
  dsimp only [t113586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153244_ok,t153245_ok,t153246_ok,t153247_ok]
  decide +kernel
def t113585 : CertTree := (.branch false t153240 [(2,t153241),(6,t153242),(8,t153243)])
theorem t113585_ok : checkTreeNode 12 85 11 [3,1,0,9,10,7,0,5,0,6,2] [] [] t113585 = true := by
  dsimp only [t113585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153240_ok,t153241_ok,t153242_ok,t153243_ok]
  decide +kernel
def t113584 : CertTree := (.advance 1 3 t153239)
theorem t113584_ok : checkTreeNode 12 85 11 [3,1,10,9,0,7,0,5,0,6,2] [] [] t113584 = true := by
  dsimp only [t113584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153239_ok]
  decide +kernel
def t113583 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113583_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,0,5,0,6,2] [10] [] t113583 = true := by
  decide +kernel
def t113582 : CertTree := (.conflictDup 6 8 8 10)
theorem t113582_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,10,5,9,6,2] [] [] t113582 = true := by
  decide +kernel
def t113581 : CertTree := (.conflictDup 4 6 8 11)
theorem t113581_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,0,5,9,6,2] [] [] t113581 = true := by
  decide +kernel
def t113580 : CertTree := (.conflictDup 3 5 8 11)
theorem t113580_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,0,5,9,6,2] [] [] t113580 = true := by
  decide +kernel
def t113579 : CertTree := (.conflictDup 0 3 7 9)
theorem t113579_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,0,5,9,6,2] [] [] t113579 = true := by
  decide +kernel
def t113578 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t113578_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,0,5,9,6,2] [10] [] t113578 = true := by
  decide +kernel
def t113577 : CertTree := (.branch false t153235 [(2,t153236),(3,t153237),(5,t153238)])
theorem t113577_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,9,5,10,6,2] [] [] t113577 = true := by
  dsimp only [t113577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153235_ok,t153236_ok,t153237_ok,t153238_ok]
  decide +kernel
def t113576 : CertTree := (.branch false t153231 [(2,t153232),(3,t153233),(8,t153234)])
theorem t113576_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,9,5,0,6,2] [] [] t113576 = true := by
  dsimp only [t113576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153231_ok,t153232_ok,t153233_ok,t153234_ok]
  decide +kernel
def t113575 : CertTree := (.branch false t153227 [(2,t153228),(5,t153229),(8,t153230)])
theorem t113575_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,9,5,0,6,2] [] [] t113575 = true := by
  dsimp only [t113575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153227_ok,t153228_ok,t153229_ok,t153230_ok]
  decide +kernel
def t113574 : CertTree := (.conflictDup 0 3 6 8)
theorem t113574_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,9,5,0,6,2] [] [] t113574 = true := by
  decide +kernel
def t113573 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113573_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,9,5,0,6,2] [10] [] t113573 = true := by
  decide +kernel
def t113572 : CertTree := (.conflictDup 4 6 8 10)
theorem t113572_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,0,5,10,6,2] [] [] t113572 = true := by
  decide +kernel
def t113571 : CertTree := (.branch false t153223 [(2,t153224),(3,t153225),(8,t153226)])
theorem t113571_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,10,5,0,6,2] [] [] t113571 = true := by
  dsimp only [t113571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153223_ok,t153224_ok,t153225_ok,t153226_ok]
  decide +kernel
def t113570 : CertTree := (.branch false t153219 [(2,t153220),(6,t153221),(8,t153222)])
theorem t113570_ok : checkTreeNode 12 85 11 [3,1,0,10,7,9,0,5,0,6,2] [] [] t113570 = true := by
  dsimp only [t113570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153219_ok,t153220_ok,t153221_ok,t153222_ok]
  decide +kernel
def t113569 : CertTree := (.advance 1 3 t153218)
theorem t113569_ok : checkTreeNode 12 85 11 [3,1,10,0,7,9,0,5,0,6,2] [] [] t113569 = true := by
  dsimp only [t113569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153218_ok]
  decide +kernel
def t113568 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113568_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,0,5,0,6,2] [10] [] t113568 = true := by
  decide +kernel
def t113567 : CertTree := (.conflictDup 3 5 8 10)
theorem t113567_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,0,5,10,6,2] [] [] t113567 = true := by
  decide +kernel
def t113566 : CertTree := (.branch false t153214 [(2,t153215),(5,t153216),(8,t153217)])
theorem t113566_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,10,5,0,6,2] [] [] t113566 = true := by
  dsimp only [t113566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153214_ok,t153215_ok,t153216_ok,t153217_ok]
  decide +kernel
def t113565 : CertTree := (.branch false t153210 [(2,t153211),(6,t153212),(8,t153213)])
theorem t113565_ok : checkTreeNode 12 85 11 [3,1,0,9,7,10,0,5,0,6,2] [] [] t113565 = true := by
  dsimp only [t113565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153210_ok,t153211_ok,t153212_ok,t153213_ok]
  decide +kernel
def t113564 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t113564_ok : checkTreeNode 12 85 11 [3,1,10,9,7,0,0,5,0,6,2] [] [] t113564 = true := by
  decide +kernel
def t113563 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113563_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,0,5,0,6,2] [10] [] t113563 = true := by
  decide +kernel
def t113562 : CertTree := (.conflictDup 6 8 8 10)
theorem t113562_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,10,5,9,6,2] [] [] t113562 = true := by
  decide +kernel
def t113561 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t113561_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,0,5,9,6,2] [] [] t113561 = true := by
  decide +kernel
def t113560 : CertTree := (.conflictDup 3 5 8 11)
theorem t113560_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,0,5,9,6,2] [] [] t113560 = true := by
  decide +kernel
def t113559 : CertTree := (.conflictDup 2 4 8 11)
theorem t113559_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,0,5,9,6,2] [] [] t113559 = true := by
  decide +kernel
def t113558 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t113558_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,0,5,9,6,2] [10] [] t113558 = true := by
  decide +kernel
def t113557 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t113557_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,9,5,10,6,2] [] [] t113557 = true := by
  decide +kernel
def t113556 : CertTree := (.branch false t153206 [(2,t153207),(4,t153208),(8,t153209)])
theorem t113556_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,9,5,0,6,2] [] [] t113556 = true := by
  dsimp only [t113556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153206_ok,t153207_ok,t153208_ok,t153209_ok]
  decide +kernel
def t113555 : CertTree := (.branch false t153202 [(2,t153203),(5,t153204),(8,t153205)])
theorem t113555_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,9,5,0,6,2] [] [] t113555 = true := by
  dsimp only [t113555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153202_ok,t153203_ok,t153204_ok,t153205_ok]
  decide +kernel
def t113554 : CertTree := (.conflictDup 0 3 6 8)
theorem t113554_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,9,5,0,6,2] [] [] t113554 = true := by
  decide +kernel
def t113553 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113553_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,9,5,0,6,2] [10] [] t113553 = true := by
  decide +kernel
def t113552 : CertTree := (.branch false t153198 [(2,t153199),(4,t153200),(6,t153201)])
theorem t113552_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,0,5,10,6,2] [] [] t113552 = true := by
  dsimp only [t113552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153198_ok,t153199_ok,t153200_ok,t153201_ok]
  decide +kernel
def t113551 : CertTree := (.branch false t153194 [(2,t153195),(4,t153196),(8,t153197)])
theorem t113551_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,10,5,0,6,2] [] [] t113551 = true := by
  dsimp only [t113551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153194_ok,t153195_ok,t153196_ok,t153197_ok]
  decide +kernel
def t113550 : CertTree := (.branch false t153190 [(2,t153191),(6,t153192),(8,t153193)])
theorem t113550_ok : checkTreeNode 12 85 11 [3,1,0,7,10,9,0,5,0,6,2] [] [] t113550 = true := by
  dsimp only [t113550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153190_ok,t153191_ok,t153192_ok,t153193_ok]
  decide +kernel
def t113549 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t113549_ok : checkTreeNode 12 85 11 [3,1,10,7,0,9,0,5,0,6,2] [] [] t113549 = true := by
  decide +kernel
def t113548 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113548_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,0,5,0,6,2] [10] [] t113548 = true := by
  decide +kernel
def t113547 : CertTree := (.conflictDup 3 5 8 10)
theorem t113547_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,0,5,10,6,2] [] [] t113547 = true := by
  decide +kernel
def t113546 : CertTree := (.branch false t153186 [(2,t153187),(5,t153188),(8,t153189)])
theorem t113546_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,10,5,0,6,2] [] [] t113546 = true := by
  dsimp only [t113546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153186_ok,t153187_ok,t153188_ok,t153189_ok]
  decide +kernel
def t113545 : CertTree := (.branch false t153182 [(2,t153183),(6,t153184),(8,t153185)])
theorem t113545_ok : checkTreeNode 12 85 11 [3,1,0,7,9,10,0,5,0,6,2] [] [] t113545 = true := by
  dsimp only [t113545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153182_ok,t153183_ok,t153184_ok,t153185_ok]
  decide +kernel
def t113544 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t113544_ok : checkTreeNode 12 85 11 [3,1,10,7,9,0,0,5,0,6,2] [] [] t113544 = true := by
  decide +kernel
def t113543 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113543_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,0,5,0,6,2] [10] [] t113543 = true := by
  decide +kernel
def t113298 : CertTree := (.conflictDup 6 8 8 11)
theorem t113298_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,5,10,7,6,2] [] [] t113298 = true := by
  decide +kernel
def t113297 : CertTree := (.branch false t152957 [(2,t152958),(3,t152959),(7,t152960)])
theorem t113297_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,5,0,7,6,2] [] [] t113297 = true := by
  dsimp only [t113297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152957_ok,t152958_ok,t152959_ok,t152960_ok]
  decide +kernel
def t113296 : CertTree := (.branch false t152953 [(2,t152954),(4,t152955),(7,t152956)])
theorem t113296_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,5,0,7,6,2] [] [] t113296 = true := by
  dsimp only [t113296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152953_ok,t152954_ok,t152955_ok,t152956_ok]
  decide +kernel
def t113295 : CertTree := (.conflictDup 0 3 5 7)
theorem t113295_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,5,0,7,6,2] [] [] t113295 = true := by
  decide +kernel
def t113294 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t113294_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,5,0,7,6,2] [10] [] t113294 = true := by
  decide +kernel
def t113293 : CertTree := (.conflictDup 6 8 8 11)
theorem t113293_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,5,10,7,6,2] [] [] t113293 = true := by
  decide +kernel
def t113292 : CertTree := (.conflictDup 5 7 8 11)
theorem t113292_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,5,0,7,6,2] [] [] t113292 = true := by
  decide +kernel
def t113291 : CertTree := (.branch false t152949 [(2,t152950),(5,t152951),(7,t152952)])
theorem t113291_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,5,0,7,6,2] [] [] t113291 = true := by
  dsimp only [t113291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152949_ok,t152950_ok,t152951_ok,t152952_ok]
  decide +kernel
def t113290 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t113290_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,5,0,7,6,2] [] [] t113290 = true := by
  decide +kernel
def t113289 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113289_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,5,0,7,6,2] [10] [] t113289 = true := by
  decide +kernel
def t113288 : CertTree := (.conflictDup 6 8 8 11)
theorem t113288_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,5,10,7,6,2] [] [] t113288 = true := by
  decide +kernel
def t113287 : CertTree := (.conflictDup 5 7 8 11)
theorem t113287_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,5,0,7,6,2] [] [] t113287 = true := by
  decide +kernel
def t113286 : CertTree := (.branch false t152945 [(2,t152946),(5,t152947),(7,t152948)])
theorem t113286_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,5,0,7,6,2] [] [] t113286 = true := by
  dsimp only [t113286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152945_ok,t152946_ok,t152947_ok,t152948_ok]
  decide +kernel
def t113285 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t113285_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,5,0,7,6,2] [] [] t113285 = true := by
  decide +kernel
def t113284 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113284_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,5,0,7,6,2] [10] [] t113284 = true := by
  decide +kernel
def t74770 : CertTree := (.branch false t113598 [(2,t113599),(3,t113600),(4,t113601),(6,t113602)])
theorem t74770_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,0,5,9,6,2] [] [] t74770 = true := by
  dsimp only [t74770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113598_ok,t113599_ok,t113600_ok,t113601_ok,t113602_ok]
  decide +kernel
def t74769 : CertTree := (.branch false t113593 [(2,t113594),(3,t113595),(4,t113596),(8,t113597)])
theorem t74769_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,9,5,0,6,2] [] [] t74769 = true := by
  dsimp only [t74769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113593_ok,t113594_ok,t113595_ok,t113596_ok,t113597_ok]
  decide +kernel
def t74768 : CertTree := (.branch false t113588 [(2,t113589),(3,t113590),(6,t113591),(8,t113592)])
theorem t74768_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,0,5,0,6,2] [] [] t74768 = true := by
  dsimp only [t74768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113588_ok,t113589_ok,t113590_ok,t113591_ok,t113592_ok]
  decide +kernel
def t74767 : CertTree := (.branch false t113583 [(2,t113584),(4,t113585),(6,t113586),(8,t113587)])
theorem t74767_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,0,5,0,6,2] [] [] t74767 = true := by
  dsimp only [t74767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113583_ok,t113584_ok,t113585_ok,t113586_ok,t113587_ok]
  decide +kernel
def t74766 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t74766_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,0,5,0,6,2] [] [] t74766 = true := by
  decide +kernel
def t74765 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t74765_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,0,5,0,6,2] [9] [] t74765 = true := by
  decide +kernel
def t74764 : CertTree := (.branch false t113578 [(2,t113579),(3,t113580),(5,t113581),(6,t113582)])
theorem t74764_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,0,5,9,6,2] [] [] t74764 = true := by
  dsimp only [t74764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113578_ok,t113579_ok,t113580_ok,t113581_ok,t113582_ok]
  decide +kernel
def t74763 : CertTree := (.branch false t113573 [(2,t113574),(3,t113575),(5,t113576),(8,t113577)])
theorem t74763_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,9,5,0,6,2] [] [] t74763 = true := by
  dsimp only [t74763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113573_ok,t113574_ok,t113575_ok,t113576_ok,t113577_ok]
  decide +kernel
def t74762 : CertTree := (.branch false t113568 [(2,t113569),(3,t113570),(6,t113571),(8,t113572)])
theorem t74762_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,0,5,0,6,2] [] [] t74762 = true := by
  dsimp only [t74762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113568_ok,t113569_ok,t113570_ok,t113571_ok,t113572_ok]
  decide +kernel
def t74761 : CertTree := (.branch false t113563 [(2,t113564),(5,t113565),(6,t113566),(8,t113567)])
theorem t74761_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,0,5,0,6,2] [] [] t74761 = true := by
  dsimp only [t74761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113563_ok,t113564_ok,t113565_ok,t113566_ok,t113567_ok]
  decide +kernel
def t74760 : CertTree := (.dual 1 [(1,p 0x4a523c63182108)] [])
theorem t74760_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,0,5,0,6,2] [] [] t74760 = true := by
  decide +kernel
def t74759 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t74759_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,0,5,0,6,2] [9] [] t74759 = true := by
  decide +kernel
def t74758 : CertTree := (.branch false t113558 [(2,t113559),(4,t113560),(5,t113561),(6,t113562)])
theorem t74758_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,0,5,9,6,2] [] [] t74758 = true := by
  dsimp only [t74758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113558_ok,t113559_ok,t113560_ok,t113561_ok,t113562_ok]
  decide +kernel
def t74757 : CertTree := (.branch false t113553 [(2,t113554),(4,t113555),(5,t113556),(8,t113557)])
theorem t74757_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,9,5,0,6,2] [] [] t74757 = true := by
  dsimp only [t74757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113553_ok,t113554_ok,t113555_ok,t113556_ok,t113557_ok]
  decide +kernel
def t74756 : CertTree := (.branch false t113548 [(2,t113549),(4,t113550),(6,t113551),(8,t113552)])
theorem t74756_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,0,5,0,6,2] [] [] t74756 = true := by
  dsimp only [t74756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113548_ok,t113549_ok,t113550_ok,t113551_ok,t113552_ok]
  decide +kernel
def t74755 : CertTree := (.branch false t113543 [(2,t113544),(5,t113545),(6,t113546),(8,t113547)])
theorem t74755_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,0,5,0,6,2] [] [] t74755 = true := by
  dsimp only [t74755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113543_ok,t113544_ok,t113545_ok,t113546_ok,t113547_ok]
  decide +kernel
def t74754 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t74754_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,0,5,0,6,2] [] [] t74754 = true := by
  decide +kernel
def t74753 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t74753_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,0,5,0,6,2] [9] [] t74753 = true := by
  decide +kernel
def t74518 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t74518_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,5,9,7,6,2] [] [] t74518 = true := by
  decide +kernel
def t74517 : CertTree := (.branch false t113294 [(2,t113295),(3,t113296),(4,t113297),(7,t113298)])
theorem t74517_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,5,0,7,6,2] [] [] t74517 = true := by
  dsimp only [t74517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113294_ok,t113295_ok,t113296_ok,t113297_ok,t113298_ok]
  decide +kernel
def t74516 : CertTree := (.branch false t113289 [(2,t113290),(3,t113291),(5,t113292),(7,t113293)])
theorem t74516_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,5,0,7,6,2] [] [] t74516 = true := by
  dsimp only [t74516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113289_ok,t113290_ok,t113291_ok,t113292_ok,t113293_ok]
  decide +kernel
def t74515 : CertTree := (.branch false t113284 [(2,t113285),(4,t113286),(5,t113287),(7,t113288)])
theorem t74515_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,5,0,7,6,2] [] [] t74515 = true := by
  dsimp only [t74515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113284_ok,t113285_ok,t113286_ok,t113287_ok,t113288_ok]
  decide +kernel
def t74514 : CertTree := (.conflictDup 0 3 8 10)
theorem t74514_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,5,0,7,6,2] [] [] t74514 = true := by
  decide +kernel
def t74513 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t74513_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,5,0,7,6,2] [9] [] t74513 = true := by
  decide +kernel
def t40237 : CertTree := (.branch false t74765 [(2,t74766),(3,t74767),(4,t74768),(6,t74769),(8,t74770)])
theorem t40237_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,5,0,6,2] [] [] t40237 = true := by
  dsimp only [t40237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74765_ok,t74766_ok,t74767_ok,t74768_ok,t74769_ok,t74770_ok]
  decide +kernel
def t40236 : CertTree := (.branch false t74759 [(2,t74760),(3,t74761),(5,t74762),(6,t74763),(8,t74764)])
theorem t40236_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,0,5,0,6,2] [] [] t40236 = true := by
  dsimp only [t40236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74759_ok,t74760_ok,t74761_ok,t74762_ok,t74763_ok,t74764_ok]
  decide +kernel
def t40235 : CertTree := (.branch false t74753 [(2,t74754),(4,t74755),(5,t74756),(6,t74757),(8,t74758)])
theorem t40235_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,0,5,0,6,2] [] [] t40235 = true := by
  dsimp only [t40235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74753_ok,t74754_ok,t74755_ok,t74756_ok,t74757_ok,t74758_ok]
  decide +kernel
def t40101 : CertTree := (.branch false t74513 [(2,t74514),(3,t74515),(4,t74516),(5,t74517),(7,t74518)])
theorem t40101_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,5,0,7,6,2] [] [] t40101 = true := by
  dsimp only [t40101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74513_ok,t74514_ok,t74515_ok,t74516_ok,t74517_ok,t74518_ok]
  decide +kernel
def t19816 : CertTree := (.advance 9 11 t40237)
theorem t19816_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,0,5,0,6,2] [] [] t19816 = true := by
  dsimp only [t19816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40237_ok]
  decide +kernel
def t19815 : CertTree := (.advance 9 11 t40236)
theorem t19815_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,0,5,0,6,2] [] [] t19815 = true := by
  dsimp only [t19815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40236_ok]
  decide +kernel
def t19814 : CertTree := (.advance 9 11 t40235)
theorem t19814_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,0,5,0,6,2] [] [] t19814 = true := by
  dsimp only [t19814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40235_ok]
  decide +kernel
def t19813 : CertTree := (.conflictDup 1 3 9 11)
theorem t19813_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,0,5,0,6,2] [] [] t19813 = true := by
  decide +kernel
def t19812 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19812_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,5,0,6,2] [7] [] t19812 = true := by
  decide +kernel
def t19776 : CertTree := (.advance 9 11 t40101)
theorem t19776_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,0,7,6,2] [] [] t19776 = true := by
  dsimp only [t19776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40101_ok]
  decide +kernel
end Pure12L85
