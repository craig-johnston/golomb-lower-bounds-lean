import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208010 : CertTree := (.conflictDup 6 8 8 11)
theorem t208010_ok : checkTreeNode 12 85 15 [3,7,0,11,1,8,14,5,13,4,2] [] [] t208010 = true := by
  decide +kernel
def t208009 : CertTree := (.conflictDup 0 3 7 11)
theorem t208009_ok : checkTreeNode 12 85 15 [3,7,14,11,1,8,0,5,13,4,2] [] [] t208009 = true := by
  decide +kernel
def t208008 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208008_ok : checkTreeNode 12 85 15 [3,7,0,11,1,8,0,5,13,4,2] [14] [] t208008 = true := by
  decide +kernel
def t201377 : CertTree := (.conflictDup 6 8 8 10)
theorem t201377_ok : checkTreeNode 12 85 14 [3,8,7,0,1,9,12,5,13,4,2] [] [] t201377 = true := by
  decide +kernel
def t201376 : CertTree := (.conflictDup 2 5 5 7)
theorem t201376_ok : checkTreeNode 12 85 14 [3,8,7,13,1,9,12,5,0,4,2] [] [] t201376 = true := by
  decide +kernel
def t201375 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201375_ok : checkTreeNode 12 85 14 [3,8,7,0,1,9,12,5,0,4,2] [13] [] t201375 = true := by
  decide +kernel
def t201374 : CertTree := (.branch false t208008 [(2,t208009),(6,t208010)])
theorem t201374_ok : checkTreeNode 12 85 14 [3,7,0,11,1,8,0,5,13,4,2] [] [] t201374 = true := by
  dsimp only [t201374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208008_ok,t208009_ok,t208010_ok]
  decide +kernel
def t201373 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t201373_ok : checkTreeNode 12 85 14 [3,7,0,11,1,8,13,5,0,4,2] [] [] t201373 = true := by
  decide +kernel
def t201372 : CertTree := (.conflictDup 1 3 3 6)
theorem t201372_ok : checkTreeNode 12 85 14 [3,7,13,11,1,8,0,5,0,4,2] [] [] t201372 = true := by
  decide +kernel
def t201371 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201371_ok : checkTreeNode 12 85 14 [3,7,0,11,1,8,0,5,0,4,2] [13] [] t201371 = true := by
  decide +kernel
def t201370 : CertTree := (.conflictDup 0 3 7 9)
theorem t201370_ok : checkTreeNode 12 85 14 [3,7,8,0,1,11,9,5,13,4,2] [] [] t201370 = true := by
  decide +kernel
def t201369 : CertTree := (.conflictDup 3 5 6 8)
theorem t201369_ok : checkTreeNode 12 85 14 [3,7,8,13,1,11,9,5,0,4,2] [] [] t201369 = true := by
  decide +kernel
def t201368 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201368_ok : checkTreeNode 12 85 14 [3,7,8,0,1,11,9,5,0,4,2] [13] [] t201368 = true := by
  decide +kernel
def t186298 : CertTree := (.conflictDup 5 8 8 11)
theorem t186298_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,8,12,11,7,3] [] [] t186298 = true := by
  decide +kernel
def t186297 : CertTree := (.conflictDup 4 7 8 11)
theorem t186297_ok : checkTreeNode 12 85 13 [2,4,0,5,12,1,8,0,11,7,3] [] [] t186297 = true := by
  decide +kernel
def t186296 : CertTree := (.conflictDup 1 4 8 11)
theorem t186296_ok : checkTreeNode 12 85 13 [2,4,12,5,0,1,8,0,11,7,3] [] [] t186296 = true := by
  decide +kernel
def t186295 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186295_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,8,0,11,7,3] [12] [] t186295 = true := by
  decide +kernel
def t186294 : CertTree := (.conflictDup 6 8 8 10)
theorem t186294_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,8,11,12,7,3] [] [] t186294 = true := by
  decide +kernel
def t186293 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186293_ok : checkTreeNode 12 85 13 [2,4,0,5,12,1,8,11,0,7,3] [] [] t186293 = true := by
  decide +kernel
def t186292 : CertTree := (.dual 5 [(1,p 0x1725281e3148)] [])
theorem t186292_ok : checkTreeNode 12 85 13 [2,4,12,5,0,1,8,11,0,7,3] [] [] t186292 = true := by
  decide +kernel
def t186291 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186291_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,8,11,0,7,3] [12] [] t186291 = true := by
  decide +kernel
def t186290 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t186290_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,9,12,7,8,3] [] [] t186290 = true := by
  decide +kernel
def t186289 : CertTree := (.conflictDup 3 6 8 11)
theorem t186289_ok : checkTreeNode 12 85 13 [2,4,0,5,12,1,9,0,7,8,3] [] [] t186289 = true := by
  decide +kernel
def t186288 : CertTree := (.conflictDup 0 3 8 11)
theorem t186288_ok : checkTreeNode 12 85 13 [2,4,12,5,0,1,9,0,7,8,3] [] [] t186288 = true := by
  decide +kernel
def t186287 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186287_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,9,0,7,8,3] [12] [] t186287 = true := by
  decide +kernel
def t186286 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t186286_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,9,7,12,8,3] [] [] t186286 = true := by
  decide +kernel
def t186285 : CertTree := (.conflictDup 3 5 5 8)
theorem t186285_ok : checkTreeNode 12 85 13 [2,4,0,5,12,1,9,7,0,8,3] [] [] t186285 = true := by
  decide +kernel
def t186284 : CertTree := (.conflictDup 1 3 6 8)
theorem t186284_ok : checkTreeNode 12 85 13 [2,4,12,5,0,1,9,7,0,8,3] [] [] t186284 = true := by
  decide +kernel
def t186283 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186283_ok : checkTreeNode 12 85 13 [2,4,0,5,0,1,9,7,0,8,3] [12] [] t186283 = true := by
  decide +kernel
def t186025 : CertTree := (.conflictDup 0 3 8 11)
theorem t186025_ok : checkTreeNode 12 85 13 [3,8,7,0,1,9,0,5,12,4,2] [] [] t186025 = true := by
  decide +kernel
def t186024 : CertTree := (.branch false t201375 [(3,t201376),(8,t201377)])
theorem t186024_ok : checkTreeNode 12 85 13 [3,8,7,0,1,9,12,5,0,4,2] [] [] t186024 = true := by
  dsimp only [t186024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201375_ok,t201376_ok,t201377_ok]
  decide +kernel
def t186023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t186023_ok : checkTreeNode 12 85 13 [3,8,7,12,1,9,0,5,0,4,2] [] [] t186023 = true := by
  decide +kernel
def t186022 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186022_ok : checkTreeNode 12 85 13 [3,8,7,0,1,9,0,5,0,4,2] [12] [] t186022 = true := by
  decide +kernel
def t186021 : CertTree := (.branch false t201371 [(2,t201372),(6,t201373),(8,t201374)])
theorem t186021_ok : checkTreeNode 12 85 13 [3,7,0,11,1,8,0,5,0,4,2] [] [] t186021 = true := by
  dsimp only [t186021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201371_ok,t201372_ok,t201373_ok,t201374_ok]
  decide +kernel
def t186020 : CertTree := (.conflictDup 1 3 8 11)
theorem t186020_ok : checkTreeNode 12 85 13 [3,7,11,0,1,8,0,5,12,4,2] [] [] t186020 = true := by
  decide +kernel
def t186019 : CertTree := (.conflictDup 0 3 4 7)
theorem t186019_ok : checkTreeNode 12 85 13 [3,7,11,0,1,8,12,5,0,4,2] [] [] t186019 = true := by
  decide +kernel
def t186018 : CertTree := (.conflictDup 0 3 3 6)
theorem t186018_ok : checkTreeNode 12 85 13 [3,7,11,12,1,8,0,5,0,4,2] [] [] t186018 = true := by
  decide +kernel
def t186017 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186017_ok : checkTreeNode 12 85 13 [3,7,11,0,1,8,0,5,0,4,2] [12] [] t186017 = true := by
  decide +kernel
def t186016 : CertTree := (.branch false t201368 [(3,t201369),(8,t201370)])
theorem t186016_ok : checkTreeNode 12 85 13 [3,7,8,0,1,11,9,5,0,4,2] [] [] t186016 = true := by
  dsimp only [t186016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201368_ok,t201369_ok,t201370_ok]
  decide +kernel
def t157427 : CertTree := (.dual 20 [(1,p 0x22414834418820c2),(2,p 0x1e314824418820c2)] [])
theorem t157427_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,11,9,8,7,3] [] [] t157427 = true := by
  decide +kernel
def t157426 : CertTree := (.conflictDup 3 6 7 9)
theorem t157426_ok : checkTreeNode 12 85 12 [2,4,0,5,11,1,0,9,8,7,3] [] [] t157426 = true := by
  decide +kernel
def t157425 : CertTree := (.conflictDup 1 3 8 10)
theorem t157425_ok : checkTreeNode 12 85 12 [2,4,11,5,0,1,0,9,8,7,3] [] [] t157425 = true := by
  decide +kernel
def t157424 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157424_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,0,9,8,7,3] [11] [] t157424 = true := by
  decide +kernel
def t157423 : CertTree := (.conflictDup 6 8 8 11)
theorem t157423_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,11,8,9,7,3] [] [] t157423 = true := by
  decide +kernel
def t157422 : CertTree := (.conflictDup 3 5 8 10)
theorem t157422_ok : checkTreeNode 12 85 12 [2,4,0,5,11,1,0,8,9,7,3] [] [] t157422 = true := by
  decide +kernel
def t157421 : CertTree := (.conflictDup 2 4 8 10)
theorem t157421_ok : checkTreeNode 12 85 12 [2,4,11,5,0,1,0,8,9,7,3] [] [] t157421 = true := by
  decide +kernel
def t157420 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157420_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,0,8,9,7,3] [11] [] t157420 = true := by
  decide +kernel
def t157419 : CertTree := (.branch false t186295 [(2,t186296),(4,t186297),(7,t186298)])
theorem t157419_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,8,0,11,7,3] [] [] t157419 = true := by
  dsimp only [t157419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186295_ok,t186296_ok,t186297_ok,t186298_ok]
  decide +kernel
def t157418 : CertTree := (.branch false t186291 [(2,t186292),(4,t186293),(8,t186294)])
theorem t157418_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,8,11,0,7,3] [] [] t157418 = true := by
  dsimp only [t157418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186291_ok,t186292_ok,t186293_ok,t186294_ok]
  decide +kernel
def t157417 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t157417_ok : checkTreeNode 12 85 12 [2,4,0,5,11,1,8,0,0,7,3] [] [] t157417 = true := by
  decide +kernel
def t157416 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t157416_ok : checkTreeNode 12 85 12 [2,4,11,5,0,1,8,0,0,7,3] [] [] t157416 = true := by
  decide +kernel
def t157415 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157415_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,8,0,0,7,3] [11] [] t157415 = true := by
  decide +kernel
def t157414 : CertTree := (.branch false t186287 [(2,t186288),(4,t186289),(7,t186290)])
theorem t157414_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,9,0,7,8,3] [] [] t157414 = true := by
  dsimp only [t157414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186287_ok,t186288_ok,t186289_ok,t186290_ok]
  decide +kernel
def t157413 : CertTree := (.branch false t186283 [(2,t186284),(4,t186285),(8,t186286)])
theorem t157413_ok : checkTreeNode 12 85 12 [2,4,0,5,0,1,9,7,0,8,3] [] [] t157413 = true := by
  dsimp only [t157413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186283_ok,t186284_ok,t186285_ok,t186286_ok]
  decide +kernel
def t157182 : CertTree := (.branch false t186022 [(3,t186023),(6,t186024),(8,t186025)])
theorem t157182_ok : checkTreeNode 12 85 12 [3,8,7,0,1,9,0,5,0,4,2] [] [] t157182 = true := by
  dsimp only [t157182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186022_ok,t186023_ok,t186024_ok,t186025_ok]
  decide +kernel
def t157181 : CertTree := (.conflictDup 1 3 7 9)
theorem t157181_ok : checkTreeNode 12 85 12 [3,7,9,0,1,0,8,5,11,4,2] [] [] t157181 = true := by
  decide +kernel
def t157180 : CertTree := (.conflictDup 0 3 5 7)
theorem t157180_ok : checkTreeNode 12 85 12 [3,7,9,0,1,11,8,5,0,4,2] [] [] t157180 = true := by
  decide +kernel
def t157179 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t157179_ok : checkTreeNode 12 85 12 [3,7,9,11,1,0,8,5,0,4,2] [] [] t157179 = true := by
  decide +kernel
def t157178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157178_ok : checkTreeNode 12 85 12 [3,7,9,0,1,0,8,5,0,4,2] [11] [] t157178 = true := by
  decide +kernel
def t157177 : CertTree := (.dual 8 [(1,p 0x111ce60e728d2c318818c2),(1,p 0x111ce60e728d1c318818c2)] [])
theorem t157177_ok : checkTreeNode 12 85 12 [3,7,0,0,1,8,0,5,11,4,2] [] [] t157177 = true := by
  decide +kernel
def t157176 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t157176_ok : checkTreeNode 12 85 12 [3,7,0,0,1,8,11,5,0,4,2] [] [] t157176 = true := by
  decide +kernel
def t157175 : CertTree := (.advance 3 5 t186021)
theorem t157175_ok : checkTreeNode 12 85 12 [3,7,0,11,1,8,0,5,0,4,2] [] [] t157175 = true := by
  dsimp only [t157175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186021_ok]
  decide +kernel
def t157174 : CertTree := (.branch false t186017 [(3,t186018),(6,t186019),(8,t186020)])
theorem t157174_ok : checkTreeNode 12 85 12 [3,7,11,0,1,8,0,5,0,4,2] [] [] t157174 = true := by
  dsimp only [t157174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186017_ok,t186018_ok,t186019_ok,t186020_ok]
  decide +kernel
def t157173 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157173_ok : checkTreeNode 12 85 12 [3,7,0,0,1,8,0,5,0,4,2] [11] [] t157173 = true := by
  decide +kernel
def t157172 : CertTree := (.conflictDup 1 3 8 10)
theorem t157172_ok : checkTreeNode 12 85 12 [3,7,8,0,1,0,9,5,11,4,2] [] [] t157172 = true := by
  decide +kernel
def t157171 : CertTree := (.advance 4 6 t186016)
theorem t157171_ok : checkTreeNode 12 85 12 [3,7,8,0,1,11,9,5,0,4,2] [] [] t157171 = true := by
  dsimp only [t157171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186016_ok]
  decide +kernel
def t157170 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157170_ok : checkTreeNode 12 85 12 [3,7,8,11,1,0,9,5,0,4,2] [] [] t157170 = true := by
  decide +kernel
def t157169 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157169_ok : checkTreeNode 12 85 12 [3,7,8,0,1,0,9,5,0,4,2] [11] [] t157169 = true := by
  decide +kernel
def t117501 : CertTree := (.branch false t157424 [(2,t157425),(4,t157426),(6,t157427)])
theorem t117501_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,0,9,8,7,3] [] [] t117501 = true := by
  dsimp only [t117501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157424_ok,t157425_ok,t157426_ok,t157427_ok]
  decide +kernel
def t117500 : CertTree := (.branch false t157420 [(2,t157421),(4,t157422),(6,t157423)])
theorem t117500_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,0,8,9,7,3] [] [] t117500 = true := by
  dsimp only [t117500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157420_ok,t157421_ok,t157422_ok,t157423_ok]
  decide +kernel
def t117499 : CertTree := (.branch false t157415 [(2,t157416),(4,t157417),(7,t157418),(8,t157419)])
theorem t117499_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,8,0,0,7,3] [] [] t117499 = true := by
  dsimp only [t117499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157415_ok,t157416_ok,t157417_ok,t157418_ok,t157419_ok]
  decide +kernel
def t117498 : CertTree := (.conflictDup 5 7 9 11)
theorem t117498_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,10,9,7,8,3] [] [] t117498 = true := by
  decide +kernel
def t117497 : CertTree := (.conflictDup 4 6 9 11)
theorem t117497_ok : checkTreeNode 12 85 11 [2,4,0,5,10,1,0,9,7,8,3] [] [] t117497 = true := by
  decide +kernel
def t117496 : CertTree := (.conflictDup 2 4 8 10)
theorem t117496_ok : checkTreeNode 12 85 11 [2,4,10,5,0,1,0,9,7,8,3] [] [] t117496 = true := by
  decide +kernel
def t117495 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117495_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,0,9,7,8,3] [10] [] t117495 = true := by
  decide +kernel
def t117494 : CertTree := (.advance 9 11 t157414)
theorem t117494_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,9,0,7,8,3] [] [] t117494 = true := by
  dsimp only [t117494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157414_ok]
  decide +kernel
def t117493 : CertTree := (.conflictDup 5 8 8 11)
theorem t117493_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,10,8,7,9,3] [] [] t117493 = true := by
  decide +kernel
def t117492 : CertTree := (.conflictDup 3 6 8 10)
theorem t117492_ok : checkTreeNode 12 85 11 [2,4,0,5,10,1,0,8,7,9,3] [] [] t117492 = true := by
  decide +kernel
def t117491 : CertTree := (.conflictDup 1 4 8 11)
theorem t117491_ok : checkTreeNode 12 85 11 [2,4,10,5,0,1,0,8,7,9,3] [] [] t117491 = true := by
  decide +kernel
def t117490 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117490_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,0,8,7,9,3] [10] [] t117490 = true := by
  decide +kernel
def t117489 : CertTree := (.conflictDup 5 7 9 11)
theorem t117489_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,10,7,9,8,3] [] [] t117489 = true := by
  decide +kernel
def t117488 : CertTree := (.conflictDup 4 6 9 11)
theorem t117488_ok : checkTreeNode 12 85 11 [2,4,0,5,10,1,0,7,9,8,3] [] [] t117488 = true := by
  decide +kernel
def t117487 : CertTree := (.conflictDup 0 3 7 9)
theorem t117487_ok : checkTreeNode 12 85 11 [2,4,10,5,0,1,0,7,9,8,3] [] [] t117487 = true := by
  decide +kernel
def t117486 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117486_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,0,7,9,8,3] [10] [] t117486 = true := by
  decide +kernel
def t117485 : CertTree := (.advance 9 11 t157413)
theorem t117485_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,9,7,0,8,3] [] [] t117485 = true := by
  dsimp only [t117485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157413_ok]
  decide +kernel
def t117484 : CertTree := (.conflictDup 6 8 8 10)
theorem t117484_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,10,7,8,9,3] [] [] t117484 = true := by
  decide +kernel
def t117483 : CertTree := (.conflictDup 3 5 7 9)
theorem t117483_ok : checkTreeNode 12 85 11 [2,4,0,5,10,1,0,7,8,9,3] [] [] t117483 = true := by
  decide +kernel
def t117482 : CertTree := (.conflictDup 2 4 7 9)
theorem t117482_ok : checkTreeNode 12 85 11 [2,4,10,5,0,1,0,7,8,9,3] [] [] t117482 = true := by
  decide +kernel
def t117481 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117481_ok : checkTreeNode 12 85 11 [2,4,0,5,0,1,0,7,8,9,3] [10] [] t117481 = true := by
  decide +kernel
def t117247 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t117247_ok : checkTreeNode 12 85 11 [3,8,9,0,1,0,7,5,10,4,2] [] [] t117247 = true := by
  decide +kernel
def t117246 : CertTree := (.conflictDup 1 3 5 7)
theorem t117246_ok : checkTreeNode 12 85 11 [3,8,9,0,1,10,7,5,0,4,2] [] [] t117246 = true := by
  decide +kernel
def t117245 : CertTree := (.conflictDup 0 2 3 5)
theorem t117245_ok : checkTreeNode 12 85 11 [3,8,9,10,1,0,7,5,0,4,2] [] [] t117245 = true := by
  decide +kernel
def t117244 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117244_ok : checkTreeNode 12 85 11 [3,8,9,0,1,0,7,5,0,4,2] [10] [] t117244 = true := by
  decide +kernel
def t117243 : CertTree := (.conflictDup 6 8 8 10)
theorem t117243_ok : checkTreeNode 12 85 11 [3,8,7,0,1,0,9,5,10,4,2] [] [] t117243 = true := by
  decide +kernel
def t117242 : CertTree := (.conflictDup 0 2 4 6)
theorem t117242_ok : checkTreeNode 12 85 11 [3,8,7,0,1,10,9,5,0,4,2] [] [] t117242 = true := by
  decide +kernel
def t117241 : CertTree := (.conflictDup 0 2 3 5)
theorem t117241_ok : checkTreeNode 12 85 11 [3,8,7,10,1,0,9,5,0,4,2] [] [] t117241 = true := by
  decide +kernel
def t117240 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117240_ok : checkTreeNode 12 85 11 [3,8,7,0,1,0,9,5,0,4,2] [10] [] t117240 = true := by
  decide +kernel
def t117239 : CertTree := (.advance 0 2 t157182)
theorem t117239_ok : checkTreeNode 12 85 11 [3,8,7,0,1,9,0,5,0,4,2] [] [] t117239 = true := by
  dsimp only [t117239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157182_ok]
  decide +kernel
def t117238 : CertTree := (.branch false t157178 [(3,t157179),(5,t157180),(8,t157181)])
theorem t117238_ok : checkTreeNode 12 85 11 [3,7,9,0,1,0,8,5,0,4,2] [] [] t117238 = true := by
  dsimp only [t117238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157178_ok,t157179_ok,t157180_ok,t157181_ok]
  decide +kernel
def t117237 : CertTree := (.branch false t157173 [(2,t157174),(3,t157175),(6,t157176),(8,t157177)])
theorem t117237_ok : checkTreeNode 12 85 11 [3,7,0,0,1,8,0,5,0,4,2] [] [] t117237 = true := by
  dsimp only [t117237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157173_ok,t157174_ok,t157175_ok,t157176_ok,t157177_ok]
  decide +kernel
def t117236 : CertTree := (.branch false t157169 [(3,t157170),(5,t157171),(8,t157172)])
theorem t117236_ok : checkTreeNode 12 85 11 [3,7,8,0,1,0,9,5,0,4,2] [] [] t117236 = true := by
  dsimp only [t117236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157169_ok,t157170_ok,t157171_ok,t157172_ok]
  decide +kernel
def t78623 : CertTree := (.advance 9 11 t117501)
theorem t78623_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,9,8,7,3] [] [] t78623 = true := by
  dsimp only [t78623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117501_ok]
  decide +kernel
def t78622 : CertTree := (.conflictDup 5 7 9 11)
theorem t78622_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,9,0,8,7,3] [] [] t78622 = true := by
  decide +kernel
def t78621 : CertTree := (.conflictDup 4 6 9 11)
theorem t78621_ok : checkTreeNode 12 85 10 [2,4,0,5,9,1,0,0,8,7,3] [] [] t78621 = true := by
  decide +kernel
def t78620 : CertTree := (.conflictDup 1 4 8 11)
theorem t78620_ok : checkTreeNode 12 85 10 [2,4,9,5,0,1,0,0,8,7,3] [] [] t78620 = true := by
  decide +kernel
def t78619 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78619_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,0,8,7,3] [9] [] t78619 = true := by
  decide +kernel
def t78618 : CertTree := (.advance 9 11 t117500)
theorem t78618_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,8,9,7,3] [] [] t78618 = true := by
  dsimp only [t78618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117500_ok]
  decide +kernel
def t78617 : CertTree := (.conflictDup 5 7 9 11)
theorem t78617_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,9,8,0,7,3] [] [] t78617 = true := by
  decide +kernel
def t78616 : CertTree := (.conflictDup 4 6 9 11)
theorem t78616_ok : checkTreeNode 12 85 10 [2,4,0,5,9,1,0,8,0,7,3] [] [] t78616 = true := by
  decide +kernel
def t78615 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78615_ok : checkTreeNode 12 85 10 [2,4,9,5,0,1,0,8,0,7,3] [] [] t78615 = true := by
  decide +kernel
def t78614 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78614_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,8,0,7,3] [9] [] t78614 = true := by
  decide +kernel
def t78613 : CertTree := (.advance 9 11 t117499)
theorem t78613_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,8,0,0,7,3] [] [] t78613 = true := by
  dsimp only [t78613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117499_ok]
  decide +kernel
def t78612 : CertTree := (.branch false t117495 [(2,t117496),(4,t117497),(6,t117498)])
theorem t78612_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,9,7,8,3] [] [] t78612 = true := by
  dsimp only [t78612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117495_ok,t117496_ok,t117497_ok,t117498_ok]
  decide +kernel
def t78611 : CertTree := (.advance 5 7 t117494)
theorem t78611_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,9,0,7,8,3] [] [] t78611 = true := by
  dsimp only [t78611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117494_ok]
  decide +kernel
def t78610 : CertTree := (.conflictDup 3 6 8 10)
theorem t78610_ok : checkTreeNode 12 85 10 [2,4,0,5,9,1,0,0,7,8,3] [] [] t78610 = true := by
  decide +kernel
def t78609 : CertTree := (.conflictDup 1 4 8 11)
theorem t78609_ok : checkTreeNode 12 85 10 [2,4,9,5,0,1,0,0,7,8,3] [] [] t78609 = true := by
  decide +kernel
def t78608 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78608_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,0,7,8,3] [9] [] t78608 = true := by
  decide +kernel
def t78607 : CertTree := (.branch false t117490 [(2,t117491),(4,t117492),(6,t117493)])
theorem t78607_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,8,7,9,3] [] [] t78607 = true := by
  dsimp only [t78607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117490_ok,t117491_ok,t117492_ok,t117493_ok]
  decide +kernel
def t78606 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t78606_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,9,8,7,0,3] [] [] t78606 = true := by
  decide +kernel
def t78605 : CertTree := (.conflictDup 3 6 7 9)
theorem t78605_ok : checkTreeNode 12 85 10 [2,4,0,5,9,1,0,8,7,0,3] [] [] t78605 = true := by
  decide +kernel
def t78604 : CertTree := (.conflictDup 0 3 7 9)
theorem t78604_ok : checkTreeNode 12 85 10 [2,4,9,5,0,1,0,8,7,0,3] [] [] t78604 = true := by
  decide +kernel
def t78603 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t78603_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,8,7,0,3] [9] [] t78603 = true := by
  decide +kernel
def t78602 : CertTree := (.branch false t117486 [(2,t117487),(4,t117488),(6,t117489)])
theorem t78602_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,7,9,8,3] [] [] t78602 = true := by
  dsimp only [t78602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117486_ok,t117487_ok,t117488_ok,t117489_ok]
  decide +kernel
def t78601 : CertTree := (.advance 5 7 t117485)
theorem t78601_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,9,7,0,8,3] [] [] t78601 = true := by
  dsimp only [t78601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117485_ok]
  decide +kernel
def t78600 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t78600_ok : checkTreeNode 12 85 10 [2,4,0,5,9,1,0,7,0,8,3] [] [] t78600 = true := by
  decide +kernel
def t78599 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78599_ok : checkTreeNode 12 85 10 [2,4,9,5,0,1,0,7,0,8,3] [] [] t78599 = true := by
  decide +kernel
def t78598 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78598_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,7,0,8,3] [9] [] t78598 = true := by
  decide +kernel
def t78597 : CertTree := (.branch false t117481 [(2,t117482),(4,t117483),(6,t117484)])
theorem t78597_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,7,8,9,3] [] [] t78597 = true := by
  dsimp only [t78597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117481_ok,t117482_ok,t117483_ok,t117484_ok]
  decide +kernel
def t78596 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t78596_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,9,7,8,0,3] [] [] t78596 = true := by
  decide +kernel
def t78595 : CertTree := (.conflictDup 3 6 7 9)
theorem t78595_ok : checkTreeNode 12 85 10 [2,4,0,5,9,1,0,7,8,0,3] [] [] t78595 = true := by
  decide +kernel
def t78594 : CertTree := (.conflictDup 0 3 7 9)
theorem t78594_ok : checkTreeNode 12 85 10 [2,4,9,5,0,1,0,7,8,0,3] [] [] t78594 = true := by
  decide +kernel
def t78593 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t78593_ok : checkTreeNode 12 85 10 [2,4,0,5,0,1,0,7,8,0,3] [9] [] t78593 = true := by
  decide +kernel
def t78302 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78302_ok : checkTreeNode 12 85 10 [3,8,0,0,1,0,7,5,9,4,2] [] [] t78302 = true := by
  decide +kernel
def t78301 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692913c618828c2),(666,p 0x1218c6),(1334,p 0x18c6)] [])
theorem t78301_ok : checkTreeNode 12 85 10 [3,8,0,0,1,9,7,5,0,4,2] [] [] t78301 = true := by
  decide +kernel
def t78300 : CertTree := (.dual 10002 [(968,p 0x5cb4a05a4e448314398834518828c2),(322,p 0x2a4a5034631418c6),(323,p 0x25291a318a)] [])
theorem t78300_ok : checkTreeNode 12 85 10 [3,8,0,9,1,0,7,5,0,4,2] [] [] t78300 = true := by
  decide +kernel
def t78299 : CertTree := (.branch false t117244 [(3,t117245),(5,t117246),(8,t117247)])
theorem t78299_ok : checkTreeNode 12 85 10 [3,8,9,0,1,0,7,5,0,4,2] [] [] t78299 = true := by
  dsimp only [t78299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117244_ok,t117245_ok,t117246_ok,t117247_ok]
  decide +kernel
def t78298 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78298_ok : checkTreeNode 12 85 10 [3,8,0,0,1,0,7,5,0,4,2] [9] [] t78298 = true := by
  decide +kernel
def t78297 : CertTree := (.conflictDup 1 3 8 11)
theorem t78297_ok : checkTreeNode 12 85 10 [3,8,7,0,1,0,0,5,9,4,2] [] [] t78297 = true := by
  decide +kernel
def t78296 : CertTree := (.branch false t117240 [(3,t117241),(5,t117242),(8,t117243)])
theorem t78296_ok : checkTreeNode 12 85 10 [3,8,7,0,1,0,9,5,0,4,2] [] [] t78296 = true := by
  dsimp only [t78296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117240_ok,t117241_ok,t117242_ok,t117243_ok]
  decide +kernel
def t78295 : CertTree := (.advance 4 6 t117239)
theorem t78295_ok : checkTreeNode 12 85 10 [3,8,7,0,1,9,0,5,0,4,2] [] [] t78295 = true := by
  dsimp only [t78295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117239_ok]
  decide +kernel
def t78294 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78294_ok : checkTreeNode 12 85 10 [3,8,7,9,1,0,0,5,0,4,2] [] [] t78294 = true := by
  decide +kernel
def t78293 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78293_ok : checkTreeNode 12 85 10 [3,8,7,0,1,0,0,5,0,4,2] [9] [] t78293 = true := by
  decide +kernel
def t78292 : CertTree := (.conflictDup 6 8 8 10)
theorem t78292_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,8,5,9,4,2] [] [] t78292 = true := by
  decide +kernel
def t78291 : CertTree := (.conflictDup 0 2 4 6)
theorem t78291_ok : checkTreeNode 12 85 10 [3,7,0,0,1,9,8,5,0,4,2] [] [] t78291 = true := by
  decide +kernel
def t78290 : CertTree := (.conflictDup 0 2 3 5)
theorem t78290_ok : checkTreeNode 12 85 10 [3,7,0,9,1,0,8,5,0,4,2] [] [] t78290 = true := by
  decide +kernel
def t78289 : CertTree := (.advance 0 2 t117238)
theorem t78289_ok : checkTreeNode 12 85 10 [3,7,9,0,1,0,8,5,0,4,2] [] [] t78289 = true := by
  dsimp only [t78289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117238_ok]
  decide +kernel
def t78288 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78288_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,8,5,0,4,2] [9] [] t78288 = true := by
  decide +kernel
def t78287 : CertTree := (.advance 0 2 t117237)
theorem t78287_ok : checkTreeNode 12 85 10 [3,7,0,0,1,8,0,5,0,4,2] [] [] t78287 = true := by
  dsimp only [t78287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117237_ok]
  decide +kernel
def t78286 : CertTree := (.conflictDup 1 3 8 11)
theorem t78286_ok : checkTreeNode 12 85 10 [3,7,8,0,1,0,0,5,9,4,2] [] [] t78286 = true := by
  decide +kernel
def t78285 : CertTree := (.advance 0 2 t117236)
theorem t78285_ok : checkTreeNode 12 85 10 [3,7,8,0,1,0,9,5,0,4,2] [] [] t78285 = true := by
  dsimp only [t78285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117236_ok]
  decide +kernel
def t78284 : CertTree := (.conflictDup 0 2 4 6)
theorem t78284_ok : checkTreeNode 12 85 10 [3,7,8,0,1,9,0,5,0,4,2] [] [] t78284 = true := by
  decide +kernel
def t78283 : CertTree := (.conflictDup 0 2 3 5)
theorem t78283_ok : checkTreeNode 12 85 10 [3,7,8,9,1,0,0,5,0,4,2] [] [] t78283 = true := by
  decide +kernel
def t78282 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78282_ok : checkTreeNode 12 85 10 [3,7,8,0,1,0,0,5,0,4,2] [9] [] t78282 = true := by
  decide +kernel
def t42772 : CertTree := (.branch false t78619 [(2,t78620),(4,t78621),(6,t78622),(7,t78623)])
theorem t42772_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,0,8,7,3] [] [] t42772 = true := by
  dsimp only [t42772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78619_ok,t78620_ok,t78621_ok,t78622_ok,t78623_ok]
  decide +kernel
def t42771 : CertTree := (.branch false t78614 [(2,t78615),(4,t78616),(6,t78617),(8,t78618)])
theorem t42771_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,8,0,7,3] [] [] t42771 = true := by
  dsimp only [t42771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78614_ok,t78615_ok,t78616_ok,t78617_ok,t78618_ok]
  decide +kernel
def t42770 : CertTree := (.advance 5 7 t78613)
theorem t42770_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,8,0,0,7,3] [] [] t42770 = true := by
  dsimp only [t42770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78613_ok]
  decide +kernel
def t42769 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t42769_ok : checkTreeNode 12 85 9 [2,4,0,5,8,1,0,0,0,7,3] [] [] t42769 = true := by
  decide +kernel
def t42768 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t42768_ok : checkTreeNode 12 85 9 [2,4,8,5,0,1,0,0,0,7,3] [] [] t42768 = true := by
  decide +kernel
def t42767 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42767_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,0,0,7,3] [8] [] t42767 = true := by
  decide +kernel
def t42766 : CertTree := (.branch false t78608 [(2,t78609),(4,t78610),(6,t78611),(7,t78612)])
theorem t42766_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,0,7,8,3] [] [] t42766 = true := by
  dsimp only [t42766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78608_ok,t78609_ok,t78610_ok,t78611_ok,t78612_ok]
  decide +kernel
def t42765 : CertTree := (.branch false t78603 [(2,t78604),(4,t78605),(6,t78606),(9,t78607)])
theorem t42765_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,8,7,0,3] [] [] t42765 = true := by
  dsimp only [t42765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78603_ok,t78604_ok,t78605_ok,t78606_ok,t78607_ok]
  decide +kernel
def t42764 : CertTree := (.dual 10002 [(1111,p 0x172d492a4a0e25061e394824418820c2),(556,p 0x172d4926420e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t42764_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,8,0,7,0,3] [] [] t42764 = true := by
  decide +kernel
def t42763 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t42763_ok : checkTreeNode 12 85 9 [2,4,0,5,8,1,0,0,7,0,3] [] [] t42763 = true := by
  decide +kernel
def t42762 : CertTree := (.dual 10001 [(95,p 0x172d492e992730f1ca40c51862883142),(1048,p 0x5cb524ba641cc3c62902946),(95,p 0x5cb524aa641cc3c62902946),(667,p 0x2e5a924511ce61a2948)] [])
theorem t42762_ok : checkTreeNode 12 85 9 [2,4,8,5,0,1,0,0,7,0,3] [] [] t42762 = true := by
  decide +kernel
def t42761 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42761_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,0,7,0,3] [8] [] t42761 = true := by
  decide +kernel
def t42760 : CertTree := (.branch false t78598 [(2,t78599),(4,t78600),(6,t78601),(8,t78602)])
theorem t42760_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,7,0,8,3] [] [] t42760 = true := by
  dsimp only [t42760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78598_ok,t78599_ok,t78600_ok,t78601_ok,t78602_ok]
  decide +kernel
def t42759 : CertTree := (.branch false t78593 [(2,t78594),(4,t78595),(6,t78596),(9,t78597)])
theorem t42759_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,7,8,0,3] [] [] t42759 = true := by
  dsimp only [t42759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78593_ok,t78594_ok,t78595_ok,t78596_ok,t78597_ok]
  decide +kernel
def t42758 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t42758_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,8,7,0,0,3] [] [] t42758 = true := by
  decide +kernel
def t42757 : CertTree := (.dual 10002 [(175,p 0x175cb4a0b96730b39441c83c618830c2),(527,p 0x175cb4a0b92730939441c834618830c2),(1403,p 0x5c94a418c6),(176,p 0x2a4a52)] [])
theorem t42757_ok : checkTreeNode 12 85 9 [2,4,0,5,8,1,0,7,0,0,3] [] [] t42757 = true := by
  decide +kernel
def t42756 : CertTree := (.dual 10002 [(1429,p 0x2eb96941120e61e3148),(714,p 0x2e992941120e61a3148)] [])
theorem t42756_ok : checkTreeNode 12 85 9 [2,4,8,5,0,1,0,7,0,0,3] [] [] t42756 = true := by
  decide +kernel
def t42755 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t42755_ok : checkTreeNode 12 85 9 [2,4,0,5,0,1,0,7,0,0,3] [8] [] t42755 = true := by
  decide +kernel
def t42536 : CertTree := (.conflictDup 6 8 8 10)
theorem t42536_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,7,5,8,4,2] [] [] t42536 = true := by
  decide +kernel
def t42535 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e25261e6962882),(1,p 0x2d291638e1882)] [])
theorem t42535_ok : checkTreeNode 12 85 9 [3,0,0,0,1,8,7,5,0,4,2] [] [] t42535 = true := by
  decide +kernel
def t42534 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t42534_ok : checkTreeNode 12 85 9 [3,0,0,8,1,0,7,5,0,4,2] [] [] t42534 = true := by
  decide +kernel
def t42533 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42533_ok : checkTreeNode 12 85 9 [3,0,8,0,1,0,7,5,0,4,2] [] [] t42533 = true := by
  decide +kernel
def t42532 : CertTree := (.branch false t78298 [(2,t78299),(3,t78300),(5,t78301),(8,t78302)])
theorem t42532_ok : checkTreeNode 12 85 9 [3,8,0,0,1,0,7,5,0,4,2] [] [] t42532 = true := by
  dsimp only [t42532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78298_ok,t78299_ok,t78300_ok,t78301_ok,t78302_ok]
  decide +kernel
def t42531 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t42531_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,7,5,0,4,2] [8] [] t42531 = true := by
  decide +kernel
def t42530 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42530_ok : checkTreeNode 12 85 9 [3,0,7,0,1,0,0,5,8,4,2] [] [] t42530 = true := by
  decide +kernel
def t42529 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42529_ok : checkTreeNode 12 85 9 [3,0,7,0,1,0,8,5,0,4,2] [] [] t42529 = true := by
  decide +kernel
def t42528 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42528_ok : checkTreeNode 12 85 9 [3,0,7,0,1,8,0,5,0,4,2] [] [] t42528 = true := by
  decide +kernel
def t42527 : CertTree := (.dual 10000 [(588,p 0xb9694174c8314398818c3162882),(294,p 0xb969415448314318818c3162882),(147,p 0x5a5244f1cc50e1882),(368,p 0x5a523cd18c50e1882),(221,p 0x4a523cd18c50e1882)] [])
theorem t42527_ok : checkTreeNode 12 85 9 [3,0,7,8,1,0,0,5,0,4,2] [] [] t42527 = true := by
  decide +kernel
def t42526 : CertTree := (.branch false t78293 [(3,t78294),(5,t78295),(6,t78296),(8,t78297)])
theorem t42526_ok : checkTreeNode 12 85 9 [3,8,7,0,1,0,0,5,0,4,2] [] [] t42526 = true := by
  dsimp only [t42526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78293_ok,t78294_ok,t78295_ok,t78296_ok,t78297_ok]
  decide +kernel
def t42525 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42525_ok : checkTreeNode 12 85 9 [3,0,7,0,1,0,0,5,0,4,2] [8] [] t42525 = true := by
  decide +kernel
def t42524 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42524_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,0,5,8,4,2] [] [] t42524 = true := by
  decide +kernel
def t42523 : CertTree := (.branch false t78288 [(2,t78289),(3,t78290),(5,t78291),(8,t78292)])
theorem t42523_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,8,5,0,4,2] [] [] t42523 = true := by
  dsimp only [t42523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78288_ok,t78289_ok,t78290_ok,t78291_ok,t78292_ok]
  decide +kernel
def t42522 : CertTree := (.advance 4 6 t78287)
theorem t42522_ok : checkTreeNode 12 85 9 [3,7,0,0,1,8,0,5,0,4,2] [] [] t42522 = true := by
  dsimp only [t42522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78287_ok]
  decide +kernel
def t42521 : CertTree := (.dual 9998 [(980,p 0xb969417448314398834518828c2),(196,p 0xb92940f34631418c6),(393,p 0x25291a318a)] [])
theorem t42521_ok : checkTreeNode 12 85 9 [3,7,0,8,1,0,0,5,0,4,2] [] [] t42521 = true := by
  decide +kernel
def t42520 : CertTree := (.branch false t78282 [(3,t78283),(5,t78284),(6,t78285),(8,t78286)])
theorem t42520_ok : checkTreeNode 12 85 9 [3,7,8,0,1,0,0,5,0,4,2] [] [] t42520 = true := by
  dsimp only [t42520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78282_ok,t78283_ok,t78284_ok,t78285_ok,t78286_ok]
  decide +kernel
def t42519 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42519_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,0,5,0,4,2] [8] [] t42519 = true := by
  decide +kernel
def t21436 : CertTree := (.branch false t42767 [(2,t42768),(4,t42769),(6,t42770),(7,t42771),(8,t42772)])
theorem t21436_ok : checkTreeNode 12 85 8 [2,4,0,5,0,1,0,0,0,7,3] [] [] t21436 = true := by
  dsimp only [t21436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42767_ok,t42768_ok,t42769_ok,t42770_ok,t42771_ok,t42772_ok]
  decide +kernel
def t21435 : CertTree := (.branch false t42761 [(2,t42762),(4,t42763),(6,t42764),(7,t42765),(9,t42766)])
theorem t21435_ok : checkTreeNode 12 85 8 [2,4,0,5,0,1,0,0,7,0,3] [] [] t21435 = true := by
  dsimp only [t21435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42761_ok,t42762_ok,t42763_ok,t42764_ok,t42765_ok,t42766_ok]
  decide +kernel
def t21434 : CertTree := (.branch false t42755 [(2,t42756),(4,t42757),(6,t42758),(8,t42759),(9,t42760)])
theorem t21434_ok : checkTreeNode 12 85 8 [2,4,0,5,0,1,0,7,0,0,3] [] [] t21434 = true := by
  dsimp only [t21434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42755_ok,t42756_ok,t42757_ok,t42758_ok,t42759_ok,t42760_ok]
  decide +kernel
def t21433 : CertTree := (.dual 10002 [(238,p 0x2ebae5a0e2d062641483c718838c2),(357,p 0x2ebaa4a0e25061e394824418820c2),(357,p 0x2ebaa4a0e25061e314824418820c2),(358,p 0x2eba6420e21061e314824418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t21433_ok : checkTreeNode 12 85 8 [2,4,0,5,0,1,7,0,0,0,3] [] [] t21433 = true := by
  decide +kernel
def t21432 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t21432_ok : checkTreeNode 12 85 8 [2,4,0,5,7,1,0,0,0,0,3] [] [] t21432 = true := by
  decide +kernel
def t21431 : CertTree := (.dual 10001 [(909,p 0xbaeba641cc3c62902946),(455,p 0x5d74d120e61a3148),(454,p 0x5d74511ce61a2948),(455,p 0x5d34511ce61a2948)] [])
theorem t21431_ok : checkTreeNode 12 85 8 [2,4,7,5,0,1,0,0,0,0,3] [] [] t21431 = true := by
  decide +kernel
def t21430 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21430_ok : checkTreeNode 12 85 8 [2,4,0,5,0,1,0,0,0,0,3] [7] [] t21430 = true := by
  decide +kernel
def t21319 : CertTree := (.dual 10003 [(93,p 0x5d324c51e6962882),(561,p 0x5d320c51e6962882),(94,p 0x5d320c51e5962882),(327,p 0x3cf1cc51638e1882),(514,p 0x3cd18c51638e1882),(93,p 0x3cd18c51638a1082),(94,p 0x1ce70a1082),(280,p 0x1084)] [])
theorem t21319_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,0,5,7,4,2] [] [] t21319 = true := by
  decide +kernel
def t21318 : CertTree := (.branch false t42531 [(1,t42532),(2,t42533),(3,t42534),(5,t42535),(8,t42536)])
theorem t21318_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,7,5,0,4,2] [] [] t21318 = true := by
  dsimp only [t21318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42531_ok,t42532_ok,t42533_ok,t42534_ok,t42535_ok,t42536_ok]
  decide +kernel
def t21317 : CertTree := (.dual 25 [(1,p 0x172d282641cc20e51a6962882),(3,p 0x172d282241cc20e51a58e1882),(5,p 0x1084)] [])
theorem t21317_ok : checkTreeNode 12 85 8 [3,0,0,0,1,7,0,5,0,4,2] [] [] t21317 = true := by
  decide +kernel
def t21316 : CertTree := (.dual 5001 [(20,p 0x172d282e992628831069a3082),(223,p 0x172d282e99062873106962882),(243,p 0x172d282a89062873106962882),(101,p 0x172d281e68c628631038a1082)] [])
theorem t21316_ok : checkTreeNode 12 85 8 [3,0,0,7,1,0,0,5,0,4,2] [] [] t21316 = true := by
  decide +kernel
def t21315 : CertTree := (.branch false t42525 [(1,t42526),(3,t42527),(5,t42528),(6,t42529),(8,t42530)])
theorem t21315_ok : checkTreeNode 12 85 8 [3,0,7,0,1,0,0,5,0,4,2] [] [] t21315 = true := by
  dsimp only [t21315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42525_ok,t42526_ok,t42527_ok,t42528_ok,t42529_ok,t42530_ok]
  decide +kernel
def t21314 : CertTree := (.branch false t42519 [(2,t42520),(3,t42521),(5,t42522),(6,t42523),(8,t42524)])
theorem t21314_ok : checkTreeNode 12 85 8 [3,7,0,0,1,0,0,5,0,4,2] [] [] t21314 = true := by
  dsimp only [t21314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42519_ok,t42520_ok,t42521_ok,t42522_ok,t42523_ok,t42524_ok]
  decide +kernel
def t21313 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21313_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,0,5,0,4,2] [7] [] t21313 = true := by
  decide +kernel
def t10316 : CertTree := (.branch false t21430 [(2,t21431),(4,t21432),(6,t21433),(7,t21434),(8,t21435),(9,t21436)])
theorem t10316_ok : checkTreeNode 12 85 7 [2,4,0,5,0,1,0,0,0,0,3] [] [] t10316 = true := by
  dsimp only [t10316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21430_ok,t21431_ok,t21432_ok,t21433_ok,t21434_ok,t21435_ok,t21436_ok]
  decide +kernel
def t10184 : CertTree := (.branch false t21313 [(1,t21314),(2,t21315),(3,t21316),(5,t21317),(6,t21318),(8,t21319)])
theorem t10184_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,0,5,0,4,2] [] [] t10184 = true := by
  dsimp only [t10184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21313_ok,t21314_ok,t21315_ok,t21316_ok,t21317_ok,t21318_ok,t21319_ok]
  decide +kernel
def t4198 : CertTree := (.conflictDup 0 2 5 7)
theorem t4198_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,5,0,0,0,3] [] [] t4198 = true := by
  decide +kernel
def t4197 : CertTree := (.conflictDup 0 2 4 6)
theorem t4197_ok : checkTreeNode 12 85 6 [2,4,0,0,5,1,0,0,0,0,3] [] [] t4197 = true := by
  decide +kernel
def t4196 : CertTree := (.advance 0 2 t10316)
theorem t4196_ok : checkTreeNode 12 85 6 [2,4,0,5,0,1,0,0,0,0,3] [] [] t4196 = true := by
  dsimp only [t4196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10316_ok]
  decide +kernel
def t4195 : CertTree := (.dual 9999 [(357,p 0x5d75d324e62268c41862083102),(714,p 0x5d74d120e61a48841842082102),(715,p 0x175533c73986922106),(714,p 0x5d34cf1ce61a2108),(714,p 0x5d344f1ce61a2108),(357,p 0x4210)] [])
theorem t4195_ok : checkTreeNode 12 85 6 [2,4,5,0,0,1,0,0,0,0,3] [] [] t4195 = true := by
  decide +kernel
def t4194 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t4194_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,0,0,0,3] [5] [] t4194 = true := by
  decide +kernel
def t4102 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t4102_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,0,5,4,2] [] [] t4102 = true := by
  decide +kernel
def t4101 : CertTree := (.advance 9 11 t10184)
theorem t4101_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,5,0,4,2] [] [] t4101 = true := by
  dsimp only [t4101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10184_ok]
  decide +kernel
end Pure12L85
