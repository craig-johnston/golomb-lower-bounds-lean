import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188956 : CertTree := (.conflictDup 3 5 8 10)
theorem t188956_ok : checkTreeNode 12 85 14 [1,9,12,11,6,2,0,5,13,4,3] [] [] t188956 = true := by
  decide +kernel
def t188955 : CertTree := (.conflictDup 1 3 4 7)
theorem t188955_ok : checkTreeNode 12 85 14 [1,9,12,11,6,2,13,5,0,4,3] [] [] t188955 = true := by
  decide +kernel
def t188954 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188954_ok : checkTreeNode 12 85 14 [1,9,12,11,6,2,0,5,0,4,3] [13] [] t188954 = true := by
  decide +kernel
def t162308 : CertTree := (.conflictDup 3 6 7 9)
theorem t162308_ok : checkTreeNode 12 85 13 [1,10,0,9,6,2,0,5,12,4,3] [] [] t162308 = true := by
  decide +kernel
def t162307 : CertTree := (.conflictDup 3 6 6 8)
theorem t162307_ok : checkTreeNode 12 85 13 [1,10,0,9,6,2,12,5,0,4,3] [] [] t162307 = true := by
  decide +kernel
def t162306 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t162306_ok : checkTreeNode 12 85 13 [1,10,12,9,6,2,0,5,0,4,3] [] [] t162306 = true := by
  decide +kernel
def t162305 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162305_ok : checkTreeNode 12 85 13 [1,10,0,9,6,2,0,5,0,4,3] [12] [] t162305 = true := by
  decide +kernel
def t162304 : CertTree := (.conflictDup 1 3 8 11)
theorem t162304_ok : checkTreeNode 12 85 13 [1,10,9,0,6,2,0,5,12,4,3] [] [] t162304 = true := by
  decide +kernel
def t162303 : CertTree := (.conflictDup 1 3 5 8)
theorem t162303_ok : checkTreeNode 12 85 13 [1,10,9,0,6,2,12,5,0,4,3] [] [] t162303 = true := by
  decide +kernel
def t162302 : CertTree := (.conflictDup 0 3 3 6)
theorem t162302_ok : checkTreeNode 12 85 13 [1,10,9,12,6,2,0,5,0,4,3] [] [] t162302 = true := by
  decide +kernel
def t162301 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162301_ok : checkTreeNode 12 85 13 [1,10,9,0,6,2,0,5,0,4,3] [12] [] t162301 = true := by
  decide +kernel
def t162300 : CertTree := (.conflictDup 3 6 8 11)
theorem t162300_ok : checkTreeNode 12 85 13 [1,9,0,11,6,2,0,5,12,4,3] [] [] t162300 = true := by
  decide +kernel
def t162299 : CertTree := (.conflictDup 3 5 6 8)
theorem t162299_ok : checkTreeNode 12 85 13 [1,9,0,11,6,2,12,5,0,4,3] [] [] t162299 = true := by
  decide +kernel
def t162298 : CertTree := (.branch false t188954 [(6,t188955),(8,t188956)])
theorem t162298_ok : checkTreeNode 12 85 13 [1,9,12,11,6,2,0,5,0,4,3] [] [] t162298 = true := by
  dsimp only [t162298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188954_ok,t188955_ok,t188956_ok]
  decide +kernel
def t162297 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162297_ok : checkTreeNode 12 85 13 [1,9,0,11,6,2,0,5,0,4,3] [12] [] t162297 = true := by
  decide +kernel
def t162296 : CertTree := (.conflictDup 0 3 7 10)
theorem t162296_ok : checkTreeNode 12 85 13 [1,9,11,0,6,2,0,5,12,4,3] [] [] t162296 = true := by
  decide +kernel
def t162295 : CertTree := (.conflictDup 1 3 4 7)
theorem t162295_ok : checkTreeNode 12 85 13 [1,9,11,0,6,2,12,5,0,4,3] [] [] t162295 = true := by
  decide +kernel
def t162294 : CertTree := (.conflictDup 1 3 3 6)
theorem t162294_ok : checkTreeNode 12 85 13 [1,9,11,12,6,2,0,5,0,4,3] [] [] t162294 = true := by
  decide +kernel
def t162293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162293_ok : checkTreeNode 12 85 13 [1,9,11,0,6,2,0,5,0,4,3] [12] [] t162293 = true := by
  decide +kernel
def t124359 : CertTree := (.branch false t162305 [(2,t162306),(6,t162307),(8,t162308)])
theorem t124359_ok : checkTreeNode 12 85 12 [1,10,0,9,6,2,0,5,0,4,3] [] [] t124359 = true := by
  dsimp only [t124359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162305_ok,t162306_ok,t162307_ok,t162308_ok]
  decide +kernel
def t124358 : CertTree := (.branch false t162301 [(3,t162302),(6,t162303),(8,t162304)])
theorem t124358_ok : checkTreeNode 12 85 12 [1,10,9,0,6,2,0,5,0,4,3] [] [] t124358 = true := by
  dsimp only [t124358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162301_ok,t162302_ok,t162303_ok,t162304_ok]
  decide +kernel
def t124357 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2)] [])
theorem t124357_ok : checkTreeNode 12 85 12 [1,9,0,0,6,2,0,5,11,4,3] [] [] t124357 = true := by
  decide +kernel
def t124356 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t124356_ok : checkTreeNode 12 85 12 [1,9,0,0,6,2,11,5,0,4,3] [] [] t124356 = true := by
  decide +kernel
def t124355 : CertTree := (.branch false t162297 [(2,t162298),(6,t162299),(8,t162300)])
theorem t124355_ok : checkTreeNode 12 85 12 [1,9,0,11,6,2,0,5,0,4,3] [] [] t124355 = true := by
  dsimp only [t124355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162297_ok,t162298_ok,t162299_ok,t162300_ok]
  decide +kernel
def t124354 : CertTree := (.branch false t162293 [(3,t162294),(6,t162295),(8,t162296)])
theorem t124354_ok : checkTreeNode 12 85 12 [1,9,11,0,6,2,0,5,0,4,3] [] [] t124354 = true := by
  dsimp only [t124354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162293_ok,t162294_ok,t162295_ok,t162296_ok]
  decide +kernel
def t124353 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t124353_ok : checkTreeNode 12 85 12 [1,9,0,0,6,2,0,5,0,4,3] [11] [] t124353 = true := by
  decide +kernel
def t124352 : CertTree := (.conflictDup 0 3 8 11)
theorem t124352_ok : checkTreeNode 12 85 12 [1,9,8,6,0,2,0,5,11,4,3] [] [] t124352 = true := by
  decide +kernel
def t124351 : CertTree := (.conflictDup 0 3 5 8)
theorem t124351_ok : checkTreeNode 12 85 12 [1,9,8,6,0,2,11,5,0,4,3] [] [] t124351 = true := by
  decide +kernel
def t124350 : CertTree := (.conflictDup 1 3 3 5)
theorem t124350_ok : checkTreeNode 12 85 12 [1,9,8,6,11,2,0,5,0,4,3] [] [] t124350 = true := by
  decide +kernel
def t124349 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124349_ok : checkTreeNode 12 85 12 [1,9,8,6,0,2,0,5,0,4,3] [11] [] t124349 = true := by
  decide +kernel
def t124348 : CertTree := (.conflictDup 6 8 8 10)
theorem t124348_ok : checkTreeNode 12 85 12 [1,8,0,6,0,2,10,5,11,4,3] [] [] t124348 = true := by
  decide +kernel
def t124347 : CertTree := (.conflictDup 3 5 5 8)
theorem t124347_ok : checkTreeNode 12 85 12 [1,8,0,6,11,2,10,5,0,4,3] [] [] t124347 = true := by
  decide +kernel
def t124346 : CertTree := (.conflictDup 2 4 5 8)
theorem t124346_ok : checkTreeNode 12 85 12 [1,8,11,6,0,2,10,5,0,4,3] [] [] t124346 = true := by
  decide +kernel
def t124345 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t124345_ok : checkTreeNode 12 85 12 [1,8,0,6,0,2,10,5,0,4,3] [11] [] t124345 = true := by
  decide +kernel
def t124344 : CertTree := (.conflictDup 3 6 8 11)
theorem t124344_ok : checkTreeNode 12 85 12 [1,8,0,6,10,2,0,5,11,4,3] [] [] t124344 = true := by
  decide +kernel
def t124343 : CertTree := (.conflictDup 3 5 6 8)
theorem t124343_ok : checkTreeNode 12 85 12 [1,8,0,6,10,2,11,5,0,4,3] [] [] t124343 = true := by
  decide +kernel
def t124342 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t124342_ok : checkTreeNode 12 85 12 [1,8,11,6,10,2,0,5,0,4,3] [] [] t124342 = true := by
  decide +kernel
def t124341 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t124341_ok : checkTreeNode 12 85 12 [1,8,0,6,10,2,0,5,0,4,3] [11] [] t124341 = true := by
  decide +kernel
def t124340 : CertTree := (.conflictDup 1 3 8 11)
theorem t124340_ok : checkTreeNode 12 85 12 [1,8,10,6,0,2,0,5,11,4,3] [] [] t124340 = true := by
  decide +kernel
def t124339 : CertTree := (.conflictDup 2 4 6 8)
theorem t124339_ok : checkTreeNode 12 85 12 [1,8,10,6,0,2,11,5,0,4,3] [] [] t124339 = true := by
  decide +kernel
def t124338 : CertTree := (.conflictDup 0 3 3 6)
theorem t124338_ok : checkTreeNode 12 85 12 [1,8,10,6,11,2,0,5,0,4,3] [] [] t124338 = true := by
  decide +kernel
def t124337 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124337_ok : checkTreeNode 12 85 12 [1,8,10,6,0,2,0,5,0,4,3] [11] [] t124337 = true := by
  decide +kernel
def t124336 : CertTree := (.conflictDup 1 3 8 10)
theorem t124336_ok : checkTreeNode 12 85 12 [1,9,6,8,0,2,0,5,11,4,3] [] [] t124336 = true := by
  decide +kernel
def t124335 : CertTree := (.conflictDup 0 3 6 8)
theorem t124335_ok : checkTreeNode 12 85 12 [1,9,6,8,0,2,11,5,0,4,3] [] [] t124335 = true := by
  decide +kernel
def t124334 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t124334_ok : checkTreeNode 12 85 12 [1,9,6,8,11,2,0,5,0,4,3] [] [] t124334 = true := by
  decide +kernel
def t124333 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124333_ok : checkTreeNode 12 85 12 [1,9,6,8,0,2,0,5,0,4,3] [11] [] t124333 = true := by
  decide +kernel
def t124332 : CertTree := (.conflictDup 0 3 8 10)
theorem t124332_ok : checkTreeNode 12 85 12 [1,8,6,0,10,2,0,5,11,4,3] [] [] t124332 = true := by
  decide +kernel
def t124331 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t124331_ok : checkTreeNode 12 85 12 [1,8,6,0,10,2,11,5,0,4,3] [] [] t124331 = true := by
  decide +kernel
def t124330 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t124330_ok : checkTreeNode 12 85 12 [1,8,6,11,10,2,0,5,0,4,3] [] [] t124330 = true := by
  decide +kernel
def t124329 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t124329_ok : checkTreeNode 12 85 12 [1,8,6,0,10,2,0,5,0,4,3] [11] [] t124329 = true := by
  decide +kernel
def t124328 : CertTree := (.conflictDup 0 3 8 10)
theorem t124328_ok : checkTreeNode 12 85 12 [1,8,6,10,0,2,0,5,11,4,3] [] [] t124328 = true := by
  decide +kernel
def t124327 : CertTree := (.conflictDup 2 4 6 8)
theorem t124327_ok : checkTreeNode 12 85 12 [1,8,6,10,0,2,11,5,0,4,3] [] [] t124327 = true := by
  decide +kernel
def t124326 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t124326_ok : checkTreeNode 12 85 12 [1,8,6,10,11,2,0,5,0,4,3] [] [] t124326 = true := by
  decide +kernel
def t124325 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124325_ok : checkTreeNode 12 85 12 [1,8,6,10,0,2,0,5,0,4,3] [11] [] t124325 = true := by
  decide +kernel
def t87243 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t87243_ok : checkTreeNode 12 85 11 [1,0,8,6,0,2,0,10,5,4,3] [] [] t87243 = true := by
  decide +kernel
def t87242 : CertTree := (.conflictDup 5 7 8 11)
theorem t87242_ok : checkTreeNode 12 85 11 [1,0,8,6,0,2,10,0,5,4,3] [] [] t87242 = true := by
  decide +kernel
def t87241 : CertTree := (.conflictDup 4 6 8 11)
theorem t87241_ok : checkTreeNode 12 85 11 [1,0,8,6,10,2,0,0,5,4,3] [] [] t87241 = true := by
  decide +kernel
def t87240 : CertTree := (.dual 10001 [(1667,p 0x55120e61a3148),(1666,p 0x113c7398314a)] [])
theorem t87240_ok : checkTreeNode 12 85 11 [1,10,8,6,0,2,0,0,5,4,3] [] [] t87240 = true := by
  decide +kernel
def t87239 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t87239_ok : checkTreeNode 12 85 11 [1,0,8,6,0,2,0,0,5,4,3] [10] [] t87239 = true := by
  decide +kernel
def t87238 : CertTree := (.conflictDup 3 6 8 11)
theorem t87238_ok : checkTreeNode 12 85 11 [1,0,0,9,6,2,0,5,10,4,3] [] [] t87238 = true := by
  decide +kernel
def t87237 : CertTree := (.conflictDup 3 5 6 8)
theorem t87237_ok : checkTreeNode 12 85 11 [1,0,0,9,6,2,10,5,0,4,3] [] [] t87237 = true := by
  decide +kernel
def t87236 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t87236_ok : checkTreeNode 12 85 11 [1,0,10,9,6,2,0,5,0,4,3] [] [] t87236 = true := by
  decide +kernel
def t87235 : CertTree := (.advance 0 2 t124359)
theorem t87235_ok : checkTreeNode 12 85 11 [1,10,0,9,6,2,0,5,0,4,3] [] [] t87235 = true := by
  dsimp only [t87235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124359_ok]
  decide +kernel
def t87234 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t87234_ok : checkTreeNode 12 85 11 [1,0,0,9,6,2,0,5,0,4,3] [10] [] t87234 = true := by
  decide +kernel
def t87233 : CertTree := (.dual 20 [(1,p 0x1120e60e728d1883122082),(3,p 0x1120e60e728d10830e1882)] [])
theorem t87233_ok : checkTreeNode 12 85 11 [1,0,9,0,6,2,0,5,10,4,3] [] [] t87233 = true := by
  decide +kernel
def t87232 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t87232_ok : checkTreeNode 12 85 11 [1,0,9,0,6,2,10,5,0,4,3] [] [] t87232 = true := by
  decide +kernel
def t87231 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t87231_ok : checkTreeNode 12 85 11 [1,0,9,10,6,2,0,5,0,4,3] [] [] t87231 = true := by
  decide +kernel
def t87230 : CertTree := (.advance 0 2 t124358)
theorem t87230_ok : checkTreeNode 12 85 11 [1,10,9,0,6,2,0,5,0,4,3] [] [] t87230 = true := by
  dsimp only [t87230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124358_ok]
  decide +kernel
def t87229 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t87229_ok : checkTreeNode 12 85 11 [1,0,9,0,6,2,0,5,0,4,3] [10] [] t87229 = true := by
  decide +kernel
def t87228 : CertTree := (.branch false t124353 [(2,t124354),(3,t124355),(6,t124356),(8,t124357)])
theorem t87228_ok : checkTreeNode 12 85 11 [1,9,0,0,6,2,0,5,0,4,3] [] [] t87228 = true := by
  dsimp only [t87228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124353_ok,t124354_ok,t124355_ok,t124356_ok,t124357_ok]
  decide +kernel
def t87227 : CertTree := (.branch false t124349 [(4,t124350),(6,t124351),(8,t124352)])
theorem t87227_ok : checkTreeNode 12 85 11 [1,9,8,6,0,2,0,5,0,4,3] [] [] t87227 = true := by
  dsimp only [t87227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124349_ok,t124350_ok,t124351_ok,t124352_ok]
  decide +kernel
def t87226 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t87226_ok : checkTreeNode 12 85 11 [1,8,0,6,0,2,0,5,10,4,3] [] [] t87226 = true := by
  decide +kernel
def t87225 : CertTree := (.branch false t124345 [(2,t124346),(4,t124347),(8,t124348)])
theorem t87225_ok : checkTreeNode 12 85 11 [1,8,0,6,0,2,10,5,0,4,3] [] [] t87225 = true := by
  dsimp only [t87225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124345_ok,t124346_ok,t124347_ok,t124348_ok]
  decide +kernel
def t87224 : CertTree := (.branch false t124341 [(2,t124342),(6,t124343),(8,t124344)])
theorem t87224_ok : checkTreeNode 12 85 11 [1,8,0,6,10,2,0,5,0,4,3] [] [] t87224 = true := by
  dsimp only [t87224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124341_ok,t124342_ok,t124343_ok,t124344_ok]
  decide +kernel
def t87223 : CertTree := (.branch false t124337 [(4,t124338),(6,t124339),(8,t124340)])
theorem t87223_ok : checkTreeNode 12 85 11 [1,8,10,6,0,2,0,5,0,4,3] [] [] t87223 = true := by
  dsimp only [t87223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124337_ok,t124338_ok,t124339_ok,t124340_ok]
  decide +kernel
def t87222 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87222_ok : checkTreeNode 12 85 11 [1,8,0,6,0,2,0,5,0,4,3] [10] [] t87222 = true := by
  decide +kernel
def t87221 : CertTree := (.branch false t124333 [(4,t124334),(6,t124335),(8,t124336)])
theorem t87221_ok : checkTreeNode 12 85 11 [1,9,6,8,0,2,0,5,0,4,3] [] [] t87221 = true := by
  dsimp only [t87221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124333_ok,t124334_ok,t124335_ok,t124336_ok]
  decide +kernel
def t87220 : CertTree := (.conflictDup 1 3 8 10)
theorem t87220_ok : checkTreeNode 12 85 11 [1,8,6,0,0,2,0,5,10,4,3] [] [] t87220 = true := by
  decide +kernel
def t87219 : CertTree := (.conflictDup 0 3 6 8)
theorem t87219_ok : checkTreeNode 12 85 11 [1,8,6,0,0,2,10,5,0,4,3] [] [] t87219 = true := by
  decide +kernel
def t87218 : CertTree := (.branch false t124329 [(3,t124330),(6,t124331),(8,t124332)])
theorem t87218_ok : checkTreeNode 12 85 11 [1,8,6,0,10,2,0,5,0,4,3] [] [] t87218 = true := by
  dsimp only [t87218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124329_ok,t124330_ok,t124331_ok,t124332_ok]
  decide +kernel
def t87217 : CertTree := (.branch false t124325 [(4,t124326),(6,t124327),(8,t124328)])
theorem t87217_ok : checkTreeNode 12 85 11 [1,8,6,10,0,2,0,5,0,4,3] [] [] t87217 = true := by
  dsimp only [t87217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124325_ok,t124326_ok,t124327_ok,t124328_ok]
  decide +kernel
def t87216 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t87216_ok : checkTreeNode 12 85 11 [1,8,6,0,0,2,0,5,0,4,3] [10] [] t87216 = true := by
  decide +kernel
def t51307 : CertTree := (.branch false t87239 [(1,t87240),(4,t87241),(6,t87242),(7,t87243)])
theorem t51307_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,0,0,5,4,3] [] [] t51307 = true := by
  dsimp only [t51307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87239_ok,t87240_ok,t87241_ok,t87242_ok,t87243_ok]
  decide +kernel
def t51306 : CertTree := (.dual 10002 [(1667,p 0x2241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t51306_ok : checkTreeNode 12 85 10 [1,0,0,0,6,2,0,5,9,4,3] [] [] t51306 = true := by
  decide +kernel
def t51305 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t51305_ok : checkTreeNode 12 85 10 [1,0,0,0,6,2,9,5,0,4,3] [] [] t51305 = true := by
  decide +kernel
def t51304 : CertTree := (.branch false t87234 [(1,t87235),(2,t87236),(6,t87237),(8,t87238)])
theorem t51304_ok : checkTreeNode 12 85 10 [1,0,0,9,6,2,0,5,0,4,3] [] [] t51304 = true := by
  dsimp only [t51304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87234_ok,t87235_ok,t87236_ok,t87237_ok,t87238_ok]
  decide +kernel
def t51303 : CertTree := (.branch false t87229 [(1,t87230),(3,t87231),(6,t87232),(8,t87233)])
theorem t51303_ok : checkTreeNode 12 85 10 [1,0,9,0,6,2,0,5,0,4,3] [] [] t51303 = true := by
  dsimp only [t51303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87229_ok,t87230_ok,t87231_ok,t87232_ok,t87233_ok]
  decide +kernel
def t51302 : CertTree := (.advance 0 2 t87228)
theorem t51302_ok : checkTreeNode 12 85 10 [1,9,0,0,6,2,0,5,0,4,3] [] [] t51302 = true := by
  dsimp only [t51302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87228_ok]
  decide +kernel
def t51301 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t51301_ok : checkTreeNode 12 85 10 [1,0,0,0,6,2,0,5,0,4,3] [9] [] t51301 = true := by
  decide +kernel
def t51300 : CertTree := (.conflictDup 3 6 8 11)
theorem t51300_ok : checkTreeNode 12 85 10 [1,0,0,6,8,2,0,5,9,4,3] [] [] t51300 = true := by
  decide +kernel
def t51299 : CertTree := (.conflictDup 3 5 6 8)
theorem t51299_ok : checkTreeNode 12 85 10 [1,0,0,6,8,2,9,5,0,4,3] [] [] t51299 = true := by
  decide +kernel
def t51298 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51298_ok : checkTreeNode 12 85 10 [1,0,9,6,8,2,0,5,0,4,3] [] [] t51298 = true := by
  decide +kernel
def t51297 : CertTree := (.conflictDup 0 2 4 6)
theorem t51297_ok : checkTreeNode 12 85 10 [1,9,0,6,8,2,0,5,0,4,3] [] [] t51297 = true := by
  decide +kernel
def t51296 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t51296_ok : checkTreeNode 12 85 10 [1,0,0,6,8,2,0,5,0,4,3] [9] [] t51296 = true := by
  decide +kernel
def t51295 : CertTree := (.conflictDup 2 4 7 9)
theorem t51295_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,0,5,9,4,3] [] [] t51295 = true := by
  decide +kernel
def t51294 : CertTree := (.conflictDup 2 4 6 8)
theorem t51294_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,9,5,0,4,3] [] [] t51294 = true := by
  decide +kernel
def t51293 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51293_ok : checkTreeNode 12 85 10 [1,0,8,6,9,2,0,5,0,4,3] [] [] t51293 = true := by
  decide +kernel
def t51292 : CertTree := (.advance 0 2 t87227)
theorem t51292_ok : checkTreeNode 12 85 10 [1,9,8,6,0,2,0,5,0,4,3] [] [] t51292 = true := by
  dsimp only [t51292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87227_ok]
  decide +kernel
def t51291 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51291_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,0,5,0,4,3] [9] [] t51291 = true := by
  decide +kernel
def t51290 : CertTree := (.branch false t87222 [(2,t87223),(4,t87224),(6,t87225),(8,t87226)])
theorem t51290_ok : checkTreeNode 12 85 10 [1,8,0,6,0,2,0,5,0,4,3] [] [] t51290 = true := by
  dsimp only [t51290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87222_ok,t87223_ok,t87224_ok,t87225_ok,t87226_ok]
  decide +kernel
def t51289 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x78e730d10830e1882)] [])
theorem t51289_ok : checkTreeNode 12 85 10 [1,0,6,0,8,2,0,5,9,4,3] [] [] t51289 = true := by
  decide +kernel
def t51288 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831e3882),(2,p 0x525210840e1882)] [])
theorem t51288_ok : checkTreeNode 12 85 10 [1,0,6,0,8,2,9,5,0,4,3] [] [] t51288 = true := by
  decide +kernel
def t51287 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51287_ok : checkTreeNode 12 85 10 [1,0,6,9,8,2,0,5,0,4,3] [] [] t51287 = true := by
  decide +kernel
def t51286 : CertTree := (.conflictDup 0 2 4 6)
theorem t51286_ok : checkTreeNode 12 85 10 [1,9,6,0,8,2,0,5,0,4,3] [] [] t51286 = true := by
  decide +kernel
def t51285 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t51285_ok : checkTreeNode 12 85 10 [1,0,6,0,8,2,0,5,0,4,3] [9] [] t51285 = true := by
  decide +kernel
def t51284 : CertTree := (.conflictDup 2 4 7 9)
theorem t51284_ok : checkTreeNode 12 85 10 [1,0,6,8,0,2,0,5,9,4,3] [] [] t51284 = true := by
  decide +kernel
def t51283 : CertTree := (.conflictDup 2 4 6 8)
theorem t51283_ok : checkTreeNode 12 85 10 [1,0,6,8,0,2,9,5,0,4,3] [] [] t51283 = true := by
  decide +kernel
def t51282 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51282_ok : checkTreeNode 12 85 10 [1,0,6,8,9,2,0,5,0,4,3] [] [] t51282 = true := by
  decide +kernel
def t51281 : CertTree := (.advance 0 2 t87221)
theorem t51281_ok : checkTreeNode 12 85 10 [1,9,6,8,0,2,0,5,0,4,3] [] [] t51281 = true := by
  dsimp only [t51281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87221_ok]
  decide +kernel
def t51280 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51280_ok : checkTreeNode 12 85 10 [1,0,6,8,0,2,0,5,0,4,3] [9] [] t51280 = true := by
  decide +kernel
def t51279 : CertTree := (.branch false t87216 [(3,t87217),(4,t87218),(6,t87219),(8,t87220)])
theorem t51279_ok : checkTreeNode 12 85 10 [1,8,6,0,0,2,0,5,0,4,3] [] [] t51279 = true := by
  dsimp only [t51279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87216_ok,t87217_ok,t87218_ok,t87219_ok,t87220_ok]
  decide +kernel
def t26875 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t26875_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,8,5,4,3] [] [] t26875 = true := by
  decide +kernel
def t26874 : CertTree := (.dual 10 [(1,p 0x5ca41c520c3c72906922082),(2,p 0x529438a1082)] [])
theorem t26874_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,8,0,5,4,3] [] [] t26874 = true := by
  decide +kernel
def t26873 : CertTree := (.dual 2 [(1,p 0x113c739848a1082)] [])
theorem t26873_ok : checkTreeNode 12 85 9 [1,0,0,6,8,2,0,0,5,4,3] [] [] t26873 = true := by
  decide +kernel
def t26872 : CertTree := (.advance 8 10 t51307)
theorem t26872_ok : checkTreeNode 12 85 9 [1,0,8,6,0,2,0,0,5,4,3] [] [] t26872 = true := by
  dsimp only [t26872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51307_ok]
  decide +kernel
def t26871 : CertTree := (.conflictDup 0 2 8 10)
theorem t26871_ok : checkTreeNode 12 85 9 [1,8,0,6,0,2,0,0,5,4,3] [] [] t26871 = true := by
  decide +kernel
def t26870 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26870_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,0,5,4,3] [8] [] t26870 = true := by
  decide +kernel
def t26869 : CertTree := (.dual 10000 [(122,p 0x2e51cc44d1883122082),(488,p 0x2241cc3cd1883122082),(488,p 0x2241cc3cd10830e1882),(487,p 0x2241cc34d10830e1882),(610,p 0x2239cc34910830e1882)] [])
theorem t26869_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,0,8,5,4,3] [] [] t26869 = true := by
  decide +kernel
def t26868 : CertTree := (.dual 10001 [(127,p 0x5cb41c5a0c4cf1c831a3082),(443,p 0x5cb41c5a0c44f1c83122082),(126,p 0x5ca41c4a0c3cf1883122082),(1329,p 0x421034910830e1882)] [])
theorem t26868_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,8,0,5,4,3] [] [] t26868 = true := by
  decide +kernel
def t26867 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(1666,p 0x89e39cc10840a1082)] [])
theorem t26867_ok : checkTreeNode 12 85 9 [1,0,6,0,8,2,0,0,5,4,3] [] [] t26867 = true := by
  decide +kernel
def t26866 : CertTree := (.dual 20 [(2,p 0x5d324e61e314818a3122082),(1,p 0x99e39cc18a50e1882),(2,p 0x89e39cc18a50a1082)] [])
theorem t26866_ok : checkTreeNode 12 85 9 [1,0,6,8,0,2,0,0,5,4,3] [] [] t26866 = true := by
  decide +kernel
def t26865 : CertTree := (.conflictDup 0 2 8 10)
theorem t26865_ok : checkTreeNode 12 85 9 [1,8,6,0,0,2,0,0,5,4,3] [] [] t26865 = true := by
  decide +kernel
def t26864 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t26864_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,0,0,5,4,3] [8] [] t26864 = true := by
  decide +kernel
def t26863 : CertTree := (.branch false t51301 [(1,t51302),(2,t51303),(3,t51304),(6,t51305),(8,t51306)])
theorem t26863_ok : checkTreeNode 12 85 9 [1,0,0,0,6,2,0,5,0,4,3] [] [] t26863 = true := by
  dsimp only [t26863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51301_ok,t51302_ok,t51303_ok,t51304_ok,t51305_ok,t51306_ok]
  decide +kernel
def t26862 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t26862_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,5,8,4,3] [] [] t26862 = true := by
  decide +kernel
def t26861 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t26861_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,8,5,0,4,3] [] [] t26861 = true := by
  decide +kernel
def t26860 : CertTree := (.branch false t51296 [(1,t51297),(2,t51298),(6,t51299),(8,t51300)])
theorem t26860_ok : checkTreeNode 12 85 9 [1,0,0,6,8,2,0,5,0,4,3] [] [] t26860 = true := by
  dsimp only [t26860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51296_ok,t51297_ok,t51298_ok,t51299_ok,t51300_ok]
  decide +kernel
def t26859 : CertTree := (.branch false t51291 [(1,t51292),(4,t51293),(6,t51294),(8,t51295)])
theorem t26859_ok : checkTreeNode 12 85 9 [1,0,8,6,0,2,0,5,0,4,3] [] [] t26859 = true := by
  dsimp only [t26859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51291_ok,t51292_ok,t51293_ok,t51294_ok,t51295_ok]
  decide +kernel
def t26858 : CertTree := (.advance 0 2 t51290)
theorem t26858_ok : checkTreeNode 12 85 9 [1,8,0,6,0,2,0,5,0,4,3] [] [] t26858 = true := by
  dsimp only [t26858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51290_ok]
  decide +kernel
def t26857 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26857_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,5,0,4,3] [8] [] t26857 = true := by
  decide +kernel
def t26856 : CertTree := (.dual 10000 [(122,p 0x2e51cc44d1883122082),(488,p 0x2241cc3cd1883122082),(488,p 0x2241cc3cd10830e1882),(487,p 0x2241cc34d10830e1882),(610,p 0x2239cc34910830e1882)] [])
theorem t26856_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,0,5,8,4,3] [] [] t26856 = true := by
  decide +kernel
def t26855 : CertTree := (.dual 9998 [(208,p 0xb96940b49c5a4c44f1883122082),(625,p 0xb96940a49c524c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t26855_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,8,5,0,4,3] [] [] t26855 = true := by
  decide +kernel
def t26854 : CertTree := (.branch false t51285 [(1,t51286),(3,t51287),(6,t51288),(8,t51289)])
theorem t26854_ok : checkTreeNode 12 85 9 [1,0,6,0,8,2,0,5,0,4,3] [] [] t26854 = true := by
  dsimp only [t26854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51285_ok,t51286_ok,t51287_ok,t51288_ok,t51289_ok]
  decide +kernel
def t26853 : CertTree := (.branch false t51280 [(1,t51281),(4,t51282),(6,t51283),(8,t51284)])
theorem t26853_ok : checkTreeNode 12 85 9 [1,0,6,8,0,2,0,5,0,4,3] [] [] t26853 = true := by
  dsimp only [t26853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51280_ok,t51281_ok,t51282_ok,t51283_ok,t51284_ok]
  decide +kernel
def t26852 : CertTree := (.advance 0 2 t51279)
theorem t26852_ok : checkTreeNode 12 85 9 [1,8,6,0,0,2,0,5,0,4,3] [] [] t26852 = true := by
  dsimp only [t26852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51279_ok]
  decide +kernel
def t26851 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t26851_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,0,5,0,4,3] [8] [] t26851 = true := by
  decide +kernel
def t13370 : CertTree := (.branch false t26870 [(1,t26871),(2,t26872),(4,t26873),(6,t26874),(7,t26875)])
theorem t13370_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,0,5,4,3] [] [] t13370 = true := by
  dsimp only [t13370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26870_ok,t26871_ok,t26872_ok,t26873_ok,t26874_ok,t26875_ok]
  decide +kernel
def t13369 : CertTree := (.branch false t26864 [(1,t26865),(3,t26866),(4,t26867),(6,t26868),(7,t26869)])
theorem t13369_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,0,5,4,3] [] [] t13369 = true := by
  dsimp only [t13369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26864_ok,t26865_ok,t26866_ok,t26867_ok,t26868_ok,t26869_ok]
  decide +kernel
def t13368 : CertTree := (.advance 4 6 t26863)
theorem t13368_ok : checkTreeNode 12 85 8 [1,0,0,0,6,2,0,5,0,4,3] [] [] t13368 = true := by
  dsimp only [t13368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26863_ok]
  decide +kernel
def t13367 : CertTree := (.branch false t26857 [(1,t26858),(2,t26859),(4,t26860),(6,t26861),(8,t26862)])
theorem t13367_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,5,0,4,3] [] [] t13367 = true := by
  dsimp only [t13367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26857_ok,t26858_ok,t26859_ok,t26860_ok,t26861_ok,t26862_ok]
  decide +kernel
def t13366 : CertTree := (.branch false t26851 [(1,t26852),(3,t26853),(4,t26854),(6,t26855),(8,t26856)])
theorem t13366_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,5,0,4,3] [] [] t13366 = true := by
  dsimp only [t13366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26851_ok,t26852_ok,t26853_ok,t26854_ok,t26855_ok,t26856_ok]
  decide +kernel
def t5946 : CertTree := (.dual 100 [(1,p 0x5cb3989a26922082),(9,p 0x4c839879a5922082),(2,p 0x44739869a38e1882),(7,p 0x44739869638e1882),(2,p 0x3c739869638a1082)] [])
theorem t5946_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,6,5,4,3] [] [] t5946 = true := by
  decide +kernel
def t5945 : CertTree := (.dual 10000 [(714,p 0xb96838b41879e7922082),(179,p 0xb92838941879248e1882),(1518,p 0x69238a1082),(982,p 0x1238a1082)] [])
theorem t5945_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,0,5,4,3] [] [] t5945 = true := by
  decide +kernel
def t5944 : CertTree := (.dual 10001 [(110,p 0xbae59cc2ce52279a3082),(769,p 0xba239cc1ce51a58e1882),(275,p 0xa9e39cc1ce51a58e1882),(384,p 0xa9e39cc1ce51a38e1882),(330,p 0xa9e39cc1ce51638e1882),(275,p 0x99e39cc1ce51638e1882),(384,p 0x99e39cc1ce51638a1082)] [])
theorem t5944_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,0,5,4,3] [] [] t5944 = true := by
  decide +kernel
def t5943 : CertTree := (.advance 9 11 t13370)
theorem t5943_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,0,5,4,3] [] [] t5943 = true := by
  dsimp only [t5943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13370_ok]
  decide +kernel
def t5942 : CertTree := (.advance 9 11 t13369)
theorem t5942_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,0,5,4,3] [] [] t5942 = true := by
  dsimp only [t5942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13369_ok]
  decide +kernel
def t5941 : CertTree := (.conflictDup 0 2 9 11)
theorem t5941_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,0,5,4,3] [] [] t5941 = true := by
  decide +kernel
def t5940 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5940_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,0,5,4,3] [6] [] t5940 = true := by
  decide +kernel
def t5939 : CertTree := (.dual 100 [(1,p 0x5cb3989a26922082),(9,p 0x4c839879a5922082),(2,p 0x44739869a38e1882),(7,p 0x44739869638e1882),(2,p 0x3c739869638a1082)] [])
theorem t5939_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,5,6,4,3] [] [] t5939 = true := by
  decide +kernel
def t5938 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(2500,p 0x59238a1082)] [])
theorem t5938_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,5,0,4,3] [] [] t5938 = true := by
  decide +kernel
def t5937 : CertTree := (.advance 9 11 t13368)
theorem t5937_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,5,0,4,3] [] [] t5937 = true := by
  dsimp only [t5937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13368_ok]
  decide +kernel
def t5936 : CertTree := (.advance 9 11 t13367)
theorem t5936_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,5,0,4,3] [] [] t5936 = true := by
  dsimp only [t5936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13367_ok]
  decide +kernel
def t5935 : CertTree := (.advance 9 11 t13366)
theorem t5935_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,5,0,4,3] [] [] t5935 = true := by
  dsimp only [t5935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13366_ok]
  decide +kernel
def t5934 : CertTree := (.conflictDup 0 2 9 11)
theorem t5934_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,5,0,4,3] [] [] t5934 = true := by
  decide +kernel
def t5933 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5933_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,5,0,4,3] [6] [] t5933 = true := by
  decide +kernel
def t2190 : CertTree := (.dual 9999 [(952,p 0x175d72d2816939344f2c518828c2),(477,p 0x2eb9294912c91c318818c2),(1428,p 0x2e5294)] [])
theorem t2190_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,2,5,0,0,0] [] [] t2190 = true := by
  decide +kernel
def t2189 : CertTree := (.dual 9997 [(413,p 0x175d75cb41c5a0c4d13c718838c2),(155,p 0x175d754a41c4a0c44f24418820c2),(466,p 0x175d74c941c420c3c924418820c2),(25,p 0x175d544841c420c3c91c318818c2),(1008,p 0xbaa4a52),(1990,p 0x2e5294)] [])
theorem t2189_ok : checkTreeNode 12 85 6 [1,3,0,0,0,5,2,0,0,0,0] [] [] t2189 = true := by
  decide +kernel
def t2188 : CertTree := (.dual 25 [(1,p 0x175d75cb41c990628f2c518828c2),(1,p 0x175d75ca41c890628f2c518828c2),(1,p 0x175d74c841c78e628b24318818c2),(1,p 0x175d744841c78e628b1c318818c2),(2,p 0x2e5294)] [])
theorem t2188_ok : checkTreeNode 12 85 6 [1,3,0,0,5,0,2,0,0,0,0] [] [] t2188 = true := by
  decide +kernel
def t2187 : CertTree := (.dual 9999 [(667,p 0x175d75ca41c99e39482c518828c2),(666,p 0x175d754941c89e394824418820c2),(2000,p 0x2e5294)] [])
theorem t2187_ok : checkTreeNode 12 85 6 [1,3,0,5,0,0,2,0,0,0,0] [] [] t2187 = true := by
  decide +kernel
def t2186 : CertTree := (.dual 10001 [(1429,p 0x175d74c941c89e58841842082102),(1428,p 0x5d755121071e5922106)] [])
theorem t2186_ok : checkTreeNode 12 85 6 [1,3,5,0,0,0,2,0,0,0,0] [] [] t2186 = true := by
  decide +kernel
def t2185 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f34518828c2),(1,p 0x2ebaeb9283913cd2c418820c2),(2,p 0x2ebaeb9083913cd24418820c2),(3,p 0x2ebae890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t2185_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,2,0,0,0,0] [5] [] t2185 = true := by
  decide +kernel
def t2184 : CertTree := (.branch false t5940 [(1,t5941),(2,t5942),(3,t5943),(4,t5944),(6,t5945),(7,t5946)])
theorem t2184_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,5,4,3] [] [] t2184 = true := by
  dsimp only [t2184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5940_ok,t5941_ok,t5942_ok,t5943_ok,t5944_ok,t5945_ok,t5946_ok]
  decide +kernel
def t2183 : CertTree := (.branch false t5933 [(1,t5934),(2,t5935),(3,t5936),(4,t5937),(6,t5938),(8,t5939)])
theorem t2183_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,5,0,4,3] [] [] t2183 = true := by
  dsimp only [t2183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5933_ok,t5934_ok,t5935_ok,t5936_ok,t5937_ok,t5938_ok,t5939_ok]
  decide +kernel
end Pure12L85
