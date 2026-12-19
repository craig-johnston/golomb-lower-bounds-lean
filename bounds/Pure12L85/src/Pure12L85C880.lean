import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207099 : CertTree := (.conflictDup 3 6 8 11)
theorem t207099_ok : checkTreeNode 12 85 15 [2,1,0,11,8,5,7,9,14,6,4] [] [] t207099 = true := by
  decide +kernel
def t207098 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t207098_ok : checkTreeNode 12 85 15 [2,1,14,11,8,5,7,9,0,6,4] [] [] t207098 = true := by
  decide +kernel
def t207097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207097_ok : checkTreeNode 12 85 15 [2,1,0,11,8,5,7,9,0,6,4] [14] [] t207097 = true := by
  decide +kernel
def t207096 : CertTree := (.conflictDup 4 7 8 10)
theorem t207096_ok : checkTreeNode 12 85 15 [2,1,0,9,8,5,7,11,14,6,4] [] [] t207096 = true := by
  decide +kernel
def t207095 : CertTree := (.conflictDup 2 4 5 8)
theorem t207095_ok : checkTreeNode 12 85 15 [2,1,14,9,8,5,7,11,0,6,4] [] [] t207095 = true := by
  decide +kernel
def t207094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207094_ok : checkTreeNode 12 85 15 [2,1,0,9,8,5,7,11,0,6,4] [14] [] t207094 = true := by
  decide +kernel
def t198819 : CertTree := (.conflictDup 3 5 6 8)
theorem t198819_ok : checkTreeNode 12 85 14 [2,1,0,9,11,5,7,13,8,6,4] [] [] t198819 = true := by
  decide +kernel
def t198818 : CertTree := (.conflictDup 1 3 8 10)
theorem t198818_ok : checkTreeNode 12 85 14 [2,1,13,9,11,5,7,0,8,6,4] [] [] t198818 = true := by
  decide +kernel
def t198817 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198817_ok : checkTreeNode 12 85 14 [2,1,0,9,11,5,7,0,8,6,4] [13] [] t198817 = true := by
  decide +kernel
def t198816 : CertTree := (.branch false t207097 [(2,t207098),(8,t207099)])
theorem t198816_ok : checkTreeNode 12 85 14 [2,1,0,11,8,5,7,9,0,6,4] [] [] t198816 = true := by
  dsimp only [t198816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207097_ok,t207098_ok,t207099_ok]
  decide +kernel
def t198815 : CertTree := (.branch false t207094 [(2,t207095),(8,t207096)])
theorem t198815_ok : checkTreeNode 12 85 14 [2,1,0,9,8,5,7,11,0,6,4] [] [] t198815 = true := by
  dsimp only [t198815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207094_ok,t207095_ok,t207096_ok]
  decide +kernel
def t198814 : CertTree := (.conflictDup 3 6 7 10)
theorem t198814_ok : checkTreeNode 12 85 14 [2,1,0,8,13,5,7,11,9,6,4] [] [] t198814 = true := by
  decide +kernel
def t198813 : CertTree := (.dual 5 [(1,p 0x1e3148)] [])
theorem t198813_ok : checkTreeNode 12 85 14 [2,1,13,8,0,5,7,11,9,6,4] [] [] t198813 = true := by
  decide +kernel
def t198812 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198812_ok : checkTreeNode 12 85 14 [2,1,0,8,0,5,7,11,9,6,4] [13] [] t198812 = true := by
  decide +kernel
def t198811 : CertTree := (.conflictDup 5 8 8 11)
theorem t198811_ok : checkTreeNode 12 85 14 [2,1,0,8,9,5,7,11,13,6,4] [] [] t198811 = true := by
  decide +kernel
def t198810 : CertTree := (.conflictDup 2 4 4 7)
theorem t198810_ok : checkTreeNode 12 85 14 [2,1,13,8,9,5,7,11,0,6,4] [] [] t198810 = true := by
  decide +kernel
def t198809 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198809_ok : checkTreeNode 12 85 14 [2,1,0,8,9,5,7,11,0,6,4] [13] [] t198809 = true := by
  decide +kernel
def t180472 : CertTree := (.conflictDup 5 8 8 11)
theorem t180472_ok : checkTreeNode 12 85 13 [2,1,0,7,11,9,5,8,12,6,4] [] [] t180472 = true := by
  decide +kernel
def t180471 : CertTree := (.conflictDup 1 3 6 8)
theorem t180471_ok : checkTreeNode 12 85 13 [2,1,12,7,11,9,5,8,0,6,4] [] [] t180471 = true := by
  decide +kernel
def t180470 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180470_ok : checkTreeNode 12 85 13 [2,1,0,7,11,9,5,8,0,6,4] [12] [] t180470 = true := by
  decide +kernel
def t180469 : CertTree := (.conflictDup 3 5 8 11)
theorem t180469_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,5,11,9,6,4] [] [] t180469 = true := by
  decide +kernel
def t180468 : CertTree := (.conflictDup 2 4 8 11)
theorem t180468_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,5,11,9,6,4] [] [] t180468 = true := by
  decide +kernel
def t180467 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180467_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,5,11,9,6,4] [12] [] t180467 = true := by
  decide +kernel
def t180466 : CertTree := (.conflictDup 4 6 7 9)
theorem t180466_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,5,9,11,6,4] [] [] t180466 = true := by
  decide +kernel
def t180465 : CertTree := (.conflictDup 1 4 7 9)
theorem t180465_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,5,9,11,6,4] [] [] t180465 = true := by
  decide +kernel
def t180464 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180464_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,5,9,11,6,4] [12] [] t180464 = true := by
  decide +kernel
def t180463 : CertTree := (.conflictDup 5 8 8 11)
theorem t180463_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,5,9,12,6,4] [] [] t180463 = true := by
  decide +kernel
def t180462 : CertTree := (.conflictDup 0 4 5 8)
theorem t180462_ok : checkTreeNode 12 85 13 [2,1,12,7,11,8,5,9,0,6,4] [] [] t180462 = true := by
  decide +kernel
def t180461 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180461_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,5,9,0,6,4] [12] [] t180461 = true := by
  decide +kernel
def t180460 : CertTree := (.conflictDup 3 7 7 11)
theorem t180460_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,5,9,12,6,4] [] [] t180460 = true := by
  decide +kernel
def t180459 : CertTree := (.conflictDup 2 4 4 6)
theorem t180459_ok : checkTreeNode 12 85 13 [2,1,12,7,8,11,5,9,0,6,4] [] [] t180459 = true := by
  decide +kernel
def t180458 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180458_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,5,9,0,6,4] [12] [] t180458 = true := by
  decide +kernel
def t180457 : CertTree := (.conflictDup 4 7 8 11)
theorem t180457_ok : checkTreeNode 12 85 13 [2,1,0,7,8,9,5,11,12,6,4] [] [] t180457 = true := by
  decide +kernel
def t180456 : CertTree := (.conflictDup 0 4 4 7)
theorem t180456_ok : checkTreeNode 12 85 13 [2,1,12,7,8,9,5,11,0,6,4] [] [] t180456 = true := by
  decide +kernel
def t180455 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180455_ok : checkTreeNode 12 85 13 [2,1,0,7,8,9,5,11,0,6,4] [12] [] t180455 = true := by
  decide +kernel
def t180425 : CertTree := (.conflictDup 4 6 8 11)
theorem t180425_ok : checkTreeNode 12 85 13 [2,1,0,8,12,5,9,11,7,6,4] [] [] t180425 = true := by
  decide +kernel
def t180424 : CertTree := (.conflictDup 1 3 8 10)
theorem t180424_ok : checkTreeNode 12 85 13 [2,1,12,8,0,5,9,11,7,6,4] [] [] t180424 = true := by
  decide +kernel
def t180423 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180423_ok : checkTreeNode 12 85 13 [2,1,0,8,0,5,9,11,7,6,4] [12] [] t180423 = true := by
  decide +kernel
def t180422 : CertTree := (.conflictDup 4 7 7 10)
theorem t180422_ok : checkTreeNode 12 85 13 [2,1,0,8,11,5,9,12,7,6,4] [] [] t180422 = true := by
  decide +kernel
def t180421 : CertTree := (.conflictDup 1 3 8 10)
theorem t180421_ok : checkTreeNode 12 85 13 [2,1,12,8,11,5,9,0,7,6,4] [] [] t180421 = true := by
  decide +kernel
def t180420 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180420_ok : checkTreeNode 12 85 13 [2,1,0,8,11,5,9,0,7,6,4] [12] [] t180420 = true := by
  decide +kernel
def t180419 : CertTree := (.conflictDup 4 7 8 11)
theorem t180419_ok : checkTreeNode 12 85 13 [2,1,0,11,8,5,9,7,12,6,4] [] [] t180419 = true := by
  decide +kernel
def t180418 : CertTree := (.conflictDup 1 3 4 6)
theorem t180418_ok : checkTreeNode 12 85 13 [2,1,12,11,8,5,9,7,0,6,4] [] [] t180418 = true := by
  decide +kernel
def t180417 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180417_ok : checkTreeNode 12 85 13 [2,1,0,11,8,5,9,7,0,6,4] [12] [] t180417 = true := by
  decide +kernel
def t180416 : CertTree := (.conflictDup 3 6 8 11)
theorem t180416_ok : checkTreeNode 12 85 13 [2,1,0,9,8,5,11,7,12,6,4] [] [] t180416 = true := by
  decide +kernel
def t180415 : CertTree := (.conflictDup 0 4 4 7)
theorem t180415_ok : checkTreeNode 12 85 13 [2,1,12,9,8,5,11,7,0,6,4] [] [] t180415 = true := by
  decide +kernel
def t180414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180414_ok : checkTreeNode 12 85 13 [2,1,0,9,8,5,11,7,0,6,4] [12] [] t180414 = true := by
  decide +kernel
def t180413 : CertTree := (.conflictDup 3 6 8 11)
theorem t180413_ok : checkTreeNode 12 85 13 [2,1,0,8,9,5,11,7,12,6,4] [] [] t180413 = true := by
  decide +kernel
def t180412 : CertTree := (.conflictDup 0 4 5 8)
theorem t180412_ok : checkTreeNode 12 85 13 [2,1,12,8,9,5,11,7,0,6,4] [] [] t180412 = true := by
  decide +kernel
def t180411 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180411_ok : checkTreeNode 12 85 13 [2,1,0,8,9,5,11,7,0,6,4] [12] [] t180411 = true := by
  decide +kernel
def t180410 : CertTree := (.branch false t198817 [(2,t198818),(7,t198819)])
theorem t180410_ok : checkTreeNode 12 85 13 [2,1,0,9,11,5,7,0,8,6,4] [] [] t180410 = true := by
  dsimp only [t180410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198817_ok,t198818_ok,t198819_ok]
  decide +kernel
def t180409 : CertTree := (.advance 4 6 t198816)
theorem t180409_ok : checkTreeNode 12 85 13 [2,1,0,11,8,5,7,9,0,6,4] [] [] t180409 = true := by
  dsimp only [t180409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198816_ok]
  decide +kernel
def t180408 : CertTree := (.advance 4 6 t198815)
theorem t180408_ok : checkTreeNode 12 85 13 [2,1,0,9,8,5,7,11,0,6,4] [] [] t180408 = true := by
  dsimp only [t180408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198815_ok]
  decide +kernel
def t180407 : CertTree := (.branch false t198812 [(2,t198813),(4,t198814)])
theorem t180407_ok : checkTreeNode 12 85 13 [2,1,0,8,0,5,7,11,9,6,4] [] [] t180407 = true := by
  dsimp only [t180407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198812_ok,t198813_ok,t198814_ok]
  decide +kernel
def t180406 : CertTree := (.branch false t198809 [(2,t198810),(8,t198811)])
theorem t180406_ok : checkTreeNode 12 85 13 [2,1,0,8,9,5,7,11,0,6,4] [] [] t180406 = true := by
  dsimp only [t180406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198809_ok,t198810_ok,t198811_ok]
  decide +kernel
def t148956 : CertTree := (.conflictDup 3 5 6 8)
theorem t148956_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,5,11,8,6,4] [] [] t148956 = true := by
  decide +kernel
def t148955 : CertTree := (.conflictDup 3 5 5 7)
theorem t148955_ok : checkTreeNode 12 85 12 [2,1,0,7,9,11,5,0,8,6,4] [] [] t148955 = true := by
  decide +kernel
def t148954 : CertTree := (.conflictDup 2 4 8 11)
theorem t148954_ok : checkTreeNode 12 85 12 [2,1,11,7,9,0,5,0,8,6,4] [] [] t148954 = true := by
  decide +kernel
def t148953 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148953_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,5,0,8,6,4] [11] [] t148953 = true := by
  decide +kernel
def t148952 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t148952_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,5,8,11,6,4] [] [] t148952 = true := by
  decide +kernel
def t148951 : CertTree := (.branch false t180470 [(2,t180471),(8,t180472)])
theorem t148951_ok : checkTreeNode 12 85 12 [2,1,0,7,11,9,5,8,0,6,4] [] [] t148951 = true := by
  dsimp only [t148951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180470_ok,t180471_ok,t180472_ok]
  decide +kernel
def t148950 : CertTree := (.conflictDup 0 3 5 7)
theorem t148950_ok : checkTreeNode 12 85 12 [2,1,11,7,0,9,5,8,0,6,4] [] [] t148950 = true := by
  decide +kernel
def t148949 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148949_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,5,8,0,6,4] [11] [] t148949 = true := by
  decide +kernel
def t148948 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148948_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,5,8,11,6,4] [] [] t148948 = true := by
  decide +kernel
def t148947 : CertTree := (.conflictDup 3 5 5 7)
theorem t148947_ok : checkTreeNode 12 85 12 [2,1,0,7,9,11,5,8,0,6,4] [] [] t148947 = true := by
  decide +kernel
def t148946 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t148946_ok : checkTreeNode 12 85 12 [2,1,11,7,9,0,5,8,0,6,4] [] [] t148946 = true := by
  decide +kernel
def t148945 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148945_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,5,8,0,6,4] [11] [] t148945 = true := by
  decide +kernel
def t148944 : CertTree := (.branch false t180467 [(2,t180468),(4,t180469)])
theorem t148944_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,5,11,9,6,4] [] [] t148944 = true := by
  dsimp only [t148944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180467_ok,t180468_ok,t180469_ok]
  decide +kernel
def t148943 : CertTree := (.conflictDup 4 6 8 11)
theorem t148943_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,5,0,9,6,4] [] [] t148943 = true := by
  decide +kernel
def t148942 : CertTree := (.conflictDup 1 4 8 11)
theorem t148942_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,5,0,9,6,4] [] [] t148942 = true := by
  decide +kernel
def t148941 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148941_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,5,0,9,6,4] [11] [] t148941 = true := by
  decide +kernel
def t148940 : CertTree := (.branch false t180464 [(2,t180465),(4,t180466)])
theorem t148940_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,5,9,11,6,4] [] [] t148940 = true := by
  dsimp only [t148940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180464_ok,t180465_ok,t180466_ok]
  decide +kernel
def t148939 : CertTree := (.branch false t180461 [(2,t180462),(8,t180463)])
theorem t148939_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,5,9,0,6,4] [] [] t148939 = true := by
  dsimp only [t148939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180461_ok,t180462_ok,t180463_ok]
  decide +kernel
def t148938 : CertTree := (.conflictDup 0 3 6 8)
theorem t148938_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,5,9,0,6,4] [] [] t148938 = true := by
  decide +kernel
def t148937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148937_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,5,9,0,6,4] [11] [] t148937 = true := by
  decide +kernel
def t148936 : CertTree := (.conflictDup 4 6 8 10)
theorem t148936_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,5,0,11,6,4] [] [] t148936 = true := by
  decide +kernel
def t148935 : CertTree := (.conflictDup 3 5 6 8)
theorem t148935_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,5,11,0,6,4] [] [] t148935 = true := by
  decide +kernel
def t148934 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t148934_ok : checkTreeNode 12 85 12 [2,1,11,7,9,8,5,0,0,6,4] [] [] t148934 = true := by
  decide +kernel
def t148933 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148933_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,5,0,0,6,4] [11] [] t148933 = true := by
  decide +kernel
def t148932 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148932_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,5,9,11,6,4] [] [] t148932 = true := by
  decide +kernel
def t148931 : CertTree := (.branch false t180458 [(2,t180459),(8,t180460)])
theorem t148931_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,5,9,0,6,4] [] [] t148931 = true := by
  dsimp only [t148931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180458_ok,t180459_ok,t180460_ok]
  decide +kernel
def t148930 : CertTree := (.conflictDup 0 3 6 8)
theorem t148930_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,5,9,0,6,4] [] [] t148930 = true := by
  decide +kernel
def t148929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148929_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,5,9,0,6,4] [11] [] t148929 = true := by
  decide +kernel
def t148928 : CertTree := (.conflictDup 4 6 8 10)
theorem t148928_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,5,0,11,6,4] [] [] t148928 = true := by
  decide +kernel
def t148927 : CertTree := (.branch false t180455 [(2,t180456),(8,t180457)])
theorem t148927_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,5,11,0,6,4] [] [] t148927 = true := by
  dsimp only [t148927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180455_ok,t180456_ok,t180457_ok]
  decide +kernel
def t148926 : CertTree := (.conflictDup 0 3 5 7)
theorem t148926_ok : checkTreeNode 12 85 12 [2,1,11,7,8,9,5,0,0,6,4] [] [] t148926 = true := by
  decide +kernel
def t148925 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148925_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,5,0,0,6,4] [11] [] t148925 = true := by
  decide +kernel
def t148899 : CertTree := (.conflictDup 4 7 7 11)
theorem t148899_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,11,8,7,6,4] [] [] t148899 = true := by
  decide +kernel
def t148898 : CertTree := (.conflictDup 3 6 7 11)
theorem t148898_ok : checkTreeNode 12 85 12 [2,1,0,11,9,5,0,8,7,6,4] [] [] t148898 = true := by
  decide +kernel
def t148897 : CertTree := (.conflictDup 0 3 4 6)
theorem t148897_ok : checkTreeNode 12 85 12 [2,1,11,0,9,5,0,8,7,6,4] [] [] t148897 = true := by
  decide +kernel
def t148896 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148896_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,0,8,7,6,4] [11] [] t148896 = true := by
  decide +kernel
def t148895 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t148895_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,11,8,7,6,4] [] [] t148895 = true := by
  decide +kernel
def t148894 : CertTree := (.conflictDup 3 6 7 11)
theorem t148894_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,0,8,7,6,4] [] [] t148894 = true := by
  decide +kernel
def t148893 : CertTree := (.conflictDup 1 4 7 10)
theorem t148893_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,0,8,7,6,4] [] [] t148893 = true := by
  decide +kernel
def t148892 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148892_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,0,8,7,6,4] [11] [] t148892 = true := by
  decide +kernel
def t148891 : CertTree := (.conflictDup 5 7 7 9)
theorem t148891_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,11,9,7,6,4] [] [] t148891 = true := by
  decide +kernel
def t148890 : CertTree := (.conflictDup 4 6 7 9)
theorem t148890_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,0,9,7,6,4] [] [] t148890 = true := by
  decide +kernel
def t148889 : CertTree := (.conflictDup 0 4 7 10)
theorem t148889_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,0,9,7,6,4] [] [] t148889 = true := by
  decide +kernel
def t148888 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148888_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,0,9,7,6,4] [11] [] t148888 = true := by
  decide +kernel
def t148887 : CertTree := (.branch false t180423 [(2,t180424),(4,t180425)])
theorem t148887_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,11,7,6,4] [] [] t148887 = true := by
  dsimp only [t148887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180423_ok,t180424_ok,t180425_ok]
  decide +kernel
def t148886 : CertTree := (.branch false t180420 [(2,t180421),(7,t180422)])
theorem t148886_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,9,0,7,6,4] [] [] t148886 = true := by
  dsimp only [t148886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180420_ok,t180421_ok,t180422_ok]
  decide +kernel
def t148885 : CertTree := (.conflictDup 0 3 5 7)
theorem t148885_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,9,0,7,6,4] [] [] t148885 = true := by
  decide +kernel
def t148884 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148884_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,0,7,6,4] [11] [] t148884 = true := by
  decide +kernel
def t148883 : CertTree := (.conflictDup 6 8 8 11)
theorem t148883_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,11,7,8,6,4] [] [] t148883 = true := by
  decide +kernel
def t148882 : CertTree := (.conflictDup 3 6 7 11)
theorem t148882_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,0,7,8,6,4] [] [] t148882 = true := by
  decide +kernel
def t148881 : CertTree := (.conflictDup 0 3 8 10)
theorem t148881_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,0,7,8,6,4] [] [] t148881 = true := by
  decide +kernel
def t148880 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148880_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,0,7,8,6,4] [11] [] t148880 = true := by
  decide +kernel
def t148879 : CertTree := (.dual 10001 [(1429,p 0xf24318818c2),(1428,p 0xb1c318818c2)] [])
theorem t148879_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,8,7,11,6,4] [] [] t148879 = true := by
  decide +kernel
def t148878 : CertTree := (.conflictDup 3 5 5 8)
theorem t148878_ok : checkTreeNode 12 85 12 [2,1,0,11,9,5,8,7,0,6,4] [] [] t148878 = true := by
  decide +kernel
def t148877 : CertTree := (.conflictDup 0 3 4 6)
theorem t148877_ok : checkTreeNode 12 85 12 [2,1,11,0,9,5,8,7,0,6,4] [] [] t148877 = true := by
  decide +kernel
def t148876 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148876_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,8,7,0,6,4] [11] [] t148876 = true := by
  decide +kernel
def t148875 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t148875_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,8,7,11,6,4] [] [] t148875 = true := by
  decide +kernel
def t148874 : CertTree := (.conflictDup 3 5 5 8)
theorem t148874_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,8,7,0,6,4] [] [] t148874 = true := by
  decide +kernel
def t148873 : CertTree := (.conflictDup 2 4 5 8)
theorem t148873_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,8,7,0,6,4] [] [] t148873 = true := by
  decide +kernel
def t148872 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148872_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,8,7,0,6,4] [11] [] t148872 = true := by
  decide +kernel
def t148871 : CertTree := (.conflictDup 5 7 7 9)
theorem t148871_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,11,7,9,6,4] [] [] t148871 = true := by
  decide +kernel
def t148870 : CertTree := (.conflictDup 3 5 8 11)
theorem t148870_ok : checkTreeNode 12 85 12 [2,1,0,11,8,5,0,7,9,6,4] [] [] t148870 = true := by
  decide +kernel
def t148869 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t148869_ok : checkTreeNode 12 85 12 [2,1,11,0,8,5,0,7,9,6,4] [] [] t148869 = true := by
  decide +kernel
def t148868 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148868_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,0,7,9,6,4] [11] [] t148868 = true := by
  decide +kernel
def t148867 : CertTree := (.conflictDup 5 8 8 11)
theorem t148867_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,9,7,11,6,4] [] [] t148867 = true := by
  decide +kernel
def t148866 : CertTree := (.branch false t180417 [(2,t180418),(8,t180419)])
theorem t148866_ok : checkTreeNode 12 85 12 [2,1,0,11,8,5,9,7,0,6,4] [] [] t148866 = true := by
  dsimp only [t148866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180417_ok,t180418_ok,t180419_ok]
  decide +kernel
def t148865 : CertTree := (.conflictDup 0 3 5 7)
theorem t148865_ok : checkTreeNode 12 85 12 [2,1,11,0,8,5,9,7,0,6,4] [] [] t148865 = true := by
  decide +kernel
def t148864 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148864_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,9,7,0,6,4] [11] [] t148864 = true := by
  decide +kernel
def t148863 : CertTree := (.conflictDup 3 5 8 10)
theorem t148863_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,0,7,11,6,4] [] [] t148863 = true := by
  decide +kernel
def t148862 : CertTree := (.branch false t180414 [(2,t180415),(8,t180416)])
theorem t148862_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,11,7,0,6,4] [] [] t148862 = true := by
  dsimp only [t148862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180414_ok,t180415_ok,t180416_ok]
  decide +kernel
def t148861 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t148861_ok : checkTreeNode 12 85 12 [2,1,11,9,8,5,0,7,0,6,4] [] [] t148861 = true := by
  decide +kernel
def t148860 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148860_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,0,7,0,6,4] [11] [] t148860 = true := by
  decide +kernel
def t148859 : CertTree := (.conflictDup 5 7 7 9)
theorem t148859_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,11,7,9,6,4] [] [] t148859 = true := by
  decide +kernel
def t148858 : CertTree := (.conflictDup 3 5 8 11)
theorem t148858_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,0,7,9,6,4] [] [] t148858 = true := by
  decide +kernel
def t148857 : CertTree := (.conflictDup 2 4 8 11)
theorem t148857_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,0,7,9,6,4] [] [] t148857 = true := by
  decide +kernel
def t148856 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148856_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,0,7,9,6,4] [11] [] t148856 = true := by
  decide +kernel
def t148855 : CertTree := (.conflictDup 5 8 8 11)
theorem t148855_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,7,11,6,4] [] [] t148855 = true := by
  decide +kernel
def t148854 : CertTree := (.conflictDup 4 6 6 8)
theorem t148854_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,9,7,0,6,4] [] [] t148854 = true := by
  decide +kernel
def t148853 : CertTree := (.conflictDup 0 3 5 7)
theorem t148853_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,9,7,0,6,4] [] [] t148853 = true := by
  decide +kernel
def t148852 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148852_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,7,0,6,4] [11] [] t148852 = true := by
  decide +kernel
def t148851 : CertTree := (.conflictDup 3 5 8 10)
theorem t148851_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,0,7,11,6,4] [] [] t148851 = true := by
  decide +kernel
def t148850 : CertTree := (.branch false t180411 [(2,t180412),(8,t180413)])
theorem t148850_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,11,7,0,6,4] [] [] t148850 = true := by
  dsimp only [t148850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180411_ok,t180412_ok,t180413_ok]
  decide +kernel
def t148849 : CertTree := (.conflictDup 0 3 4 6)
theorem t148849_ok : checkTreeNode 12 85 12 [2,1,11,8,9,5,0,7,0,6,4] [] [] t148849 = true := by
  decide +kernel
def t148848 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148848_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,0,7,0,6,4] [11] [] t148848 = true := by
  decide +kernel
def t148847 : CertTree := (.conflictDup 6 8 8 11)
theorem t148847_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,7,11,8,6,4] [] [] t148847 = true := by
  decide +kernel
def t148846 : CertTree := (.advance 5 7 t180410)
theorem t148846_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,7,0,8,6,4] [] [] t148846 = true := by
  dsimp only [t148846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180410_ok]
  decide +kernel
def t148845 : CertTree := (.conflictDup 0 3 8 10)
theorem t148845_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,7,0,8,6,4] [] [] t148845 = true := by
  decide +kernel
def t148844 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148844_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,7,0,8,6,4] [11] [] t148844 = true := by
  decide +kernel
def t148843 : CertTree := (.conflictDup 4 7 8 11)
theorem t148843_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,7,8,11,6,4] [] [] t148843 = true := by
  decide +kernel
def t148842 : CertTree := (.conflictDup 3 5 5 8)
theorem t148842_ok : checkTreeNode 12 85 12 [2,1,0,11,9,5,7,8,0,6,4] [] [] t148842 = true := by
  decide +kernel
def t148841 : CertTree := (.conflictDup 1 3 5 7)
theorem t148841_ok : checkTreeNode 12 85 12 [2,1,11,0,9,5,7,8,0,6,4] [] [] t148841 = true := by
  decide +kernel
def t148840 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148840_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,7,8,0,6,4] [11] [] t148840 = true := by
  decide +kernel
def t148839 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t148839_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,7,8,11,6,4] [] [] t148839 = true := by
  decide +kernel
def t148838 : CertTree := (.conflictDup 3 5 5 8)
theorem t148838_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,7,8,0,6,4] [] [] t148838 = true := by
  decide +kernel
def t148837 : CertTree := (.conflictDup 2 4 5 8)
theorem t148837_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,7,8,0,6,4] [] [] t148837 = true := by
  decide +kernel
def t148836 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148836_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,7,8,0,6,4] [11] [] t148836 = true := by
  decide +kernel
def t148835 : CertTree := (.conflictDup 4 7 7 9)
theorem t148835_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,7,11,9,6,4] [] [] t148835 = true := by
  decide +kernel
def t148834 : CertTree := (.conflictDup 3 5 8 11)
theorem t148834_ok : checkTreeNode 12 85 12 [2,1,0,11,8,5,7,0,9,6,4] [] [] t148834 = true := by
  decide +kernel
def t148833 : CertTree := (.conflictDup 1 3 5 7)
theorem t148833_ok : checkTreeNode 12 85 12 [2,1,11,0,8,5,7,0,9,6,4] [] [] t148833 = true := by
  decide +kernel
def t148832 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t148832_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,7,0,9,6,4] [11] [] t148832 = true := by
  decide +kernel
def t148831 : CertTree := (.conflictDup 5 8 8 11)
theorem t148831_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,7,9,11,6,4] [] [] t148831 = true := by
  decide +kernel
def t148830 : CertTree := (.advance 5 7 t180409)
theorem t148830_ok : checkTreeNode 12 85 12 [2,1,0,11,8,5,7,9,0,6,4] [] [] t148830 = true := by
  dsimp only [t148830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180409_ok]
  decide +kernel
def t148829 : CertTree := (.conflictDup 1 3 5 7)
theorem t148829_ok : checkTreeNode 12 85 12 [2,1,11,0,8,5,7,9,0,6,4] [] [] t148829 = true := by
  decide +kernel
def t148828 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148828_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,7,9,0,6,4] [11] [] t148828 = true := by
  decide +kernel
def t148827 : CertTree := (.conflictDup 3 5 8 10)
theorem t148827_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,7,0,11,6,4] [] [] t148827 = true := by
  decide +kernel
def t148826 : CertTree := (.advance 5 7 t180408)
theorem t148826_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,7,11,0,6,4] [] [] t148826 = true := by
  dsimp only [t148826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180408_ok]
  decide +kernel
def t148825 : CertTree := (.conflictDup 1 3 5 7)
theorem t148825_ok : checkTreeNode 12 85 12 [2,1,11,9,8,5,7,0,0,6,4] [] [] t148825 = true := by
  decide +kernel
def t148824 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148824_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,7,0,0,6,4] [11] [] t148824 = true := by
  decide +kernel
def t148823 : CertTree := (.advance 5 7 t180407)
theorem t148823_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,11,9,6,4] [] [] t148823 = true := by
  dsimp only [t148823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180407_ok]
  decide +kernel
def t148822 : CertTree := (.conflictDup 3 5 8 11)
theorem t148822_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,7,0,9,6,4] [] [] t148822 = true := by
  decide +kernel
def t148821 : CertTree := (.conflictDup 2 4 8 11)
theorem t148821_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,7,0,9,6,4] [] [] t148821 = true := by
  decide +kernel
def t148820 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148820_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,0,9,6,4] [11] [] t148820 = true := by
  decide +kernel
def t148819 : CertTree := (.conflictDup 5 8 8 11)
theorem t148819_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,9,11,6,4] [] [] t148819 = true := by
  decide +kernel
def t148818 : CertTree := (.conflictDup 4 6 6 8)
theorem t148818_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,7,9,0,6,4] [] [] t148818 = true := by
  decide +kernel
def t148817 : CertTree := (.conflictDup 1 3 5 7)
theorem t148817_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,7,9,0,6,4] [] [] t148817 = true := by
  decide +kernel
def t148816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148816_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,9,0,6,4] [11] [] t148816 = true := by
  decide +kernel
def t148815 : CertTree := (.conflictDup 4 7 8 11)
theorem t148815_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,7,0,11,6,4] [] [] t148815 = true := by
  decide +kernel
def t148814 : CertTree := (.advance 5 7 t180406)
theorem t148814_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,7,11,0,6,4] [] [] t148814 = true := by
  dsimp only [t148814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180406_ok]
  decide +kernel
def t148813 : CertTree := (.conflictDup 1 3 5 7)
theorem t148813_ok : checkTreeNode 12 85 12 [2,1,11,8,9,5,7,0,0,6,4] [] [] t148813 = true := by
  decide +kernel
def t148812 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148812_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,7,0,0,6,4] [11] [] t148812 = true := by
  decide +kernel
def t109579 : CertTree := (.branch false t148953 [(2,t148954),(5,t148955),(7,t148956)])
theorem t109579_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,5,0,8,6,4] [] [] t109579 = true := by
  dsimp only [t109579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148953_ok,t148954_ok,t148955_ok,t148956_ok]
  decide +kernel
def t109578 : CertTree := (.branch false t148949 [(2,t148950),(4,t148951),(8,t148952)])
theorem t109578_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,5,8,0,6,4] [] [] t109578 = true := by
  dsimp only [t109578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148949_ok,t148950_ok,t148951_ok,t148952_ok]
  decide +kernel
def t109577 : CertTree := (.branch false t148945 [(2,t148946),(5,t148947),(8,t148948)])
theorem t109577_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,5,8,0,6,4] [] [] t109577 = true := by
  dsimp only [t109577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148945_ok,t148946_ok,t148947_ok,t148948_ok]
  decide +kernel
def t109576 : CertTree := (.branch false t148941 [(2,t148942),(4,t148943),(7,t148944)])
theorem t109576_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,5,0,9,6,4] [] [] t109576 = true := by
  dsimp only [t109576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148941_ok,t148942_ok,t148943_ok,t148944_ok]
  decide +kernel
def t109575 : CertTree := (.branch false t148937 [(2,t148938),(4,t148939),(8,t148940)])
theorem t109575_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,5,9,0,6,4] [] [] t109575 = true := by
  dsimp only [t109575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148937_ok,t148938_ok,t148939_ok,t148940_ok]
  decide +kernel
def t109574 : CertTree := (.branch false t148933 [(2,t148934),(7,t148935),(8,t148936)])
theorem t109574_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,5,0,0,6,4] [] [] t109574 = true := by
  dsimp only [t109574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148933_ok,t148934_ok,t148935_ok,t148936_ok]
  decide +kernel
def t109573 : CertTree := (.branch false t148929 [(2,t148930),(5,t148931),(8,t148932)])
theorem t109573_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,5,9,0,6,4] [] [] t109573 = true := by
  dsimp only [t109573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148929_ok,t148930_ok,t148931_ok,t148932_ok]
  decide +kernel
def t109572 : CertTree := (.branch false t148925 [(2,t148926),(7,t148927),(8,t148928)])
theorem t109572_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,5,0,0,6,4] [] [] t109572 = true := by
  dsimp only [t109572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148925_ok,t148926_ok,t148927_ok,t148928_ok]
  decide +kernel
def t109397 : CertTree := (.branch false t148896 [(2,t148897),(3,t148898),(6,t148899)])
theorem t109397_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,0,8,7,6,4] [] [] t109397 = true := by
  dsimp only [t109397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148896_ok,t148897_ok,t148898_ok,t148899_ok]
  decide +kernel
def t109396 : CertTree := (.branch false t148892 [(2,t148893),(4,t148894),(6,t148895)])
theorem t109396_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,0,8,7,6,4] [] [] t109396 = true := by
  dsimp only [t109396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148892_ok,t148893_ok,t148894_ok,t148895_ok]
  decide +kernel
def t109395 : CertTree := (.branch false t148888 [(2,t148889),(4,t148890),(6,t148891)])
theorem t109395_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,0,9,7,6,4] [] [] t109395 = true := by
  dsimp only [t109395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148888_ok,t148889_ok,t148890_ok,t148891_ok]
  decide +kernel
def t109394 : CertTree := (.branch false t148884 [(2,t148885),(4,t148886),(7,t148887)])
theorem t109394_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,0,7,6,4] [] [] t109394 = true := by
  dsimp only [t109394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148884_ok,t148885_ok,t148886_ok,t148887_ok]
  decide +kernel
def t109393 : CertTree := (.branch false t148880 [(2,t148881),(4,t148882),(6,t148883)])
theorem t109393_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,0,7,8,6,4] [] [] t109393 = true := by
  dsimp only [t109393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148880_ok,t148881_ok,t148882_ok,t148883_ok]
  decide +kernel
def t109392 : CertTree := (.branch false t148876 [(2,t148877),(3,t148878),(8,t148879)])
theorem t109392_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,8,7,0,6,4] [] [] t109392 = true := by
  dsimp only [t109392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148876_ok,t148877_ok,t148878_ok,t148879_ok]
  decide +kernel
def t109391 : CertTree := (.branch false t148872 [(2,t148873),(4,t148874),(8,t148875)])
theorem t109391_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,8,7,0,6,4] [] [] t109391 = true := by
  dsimp only [t109391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148872_ok,t148873_ok,t148874_ok,t148875_ok]
  decide +kernel
def t109390 : CertTree := (.branch false t148868 [(2,t148869),(3,t148870),(6,t148871)])
theorem t109390_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,0,7,9,6,4] [] [] t109390 = true := by
  dsimp only [t109390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148868_ok,t148869_ok,t148870_ok,t148871_ok]
  decide +kernel
def t109389 : CertTree := (.branch false t148864 [(2,t148865),(3,t148866),(8,t148867)])
theorem t109389_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,9,7,0,6,4] [] [] t109389 = true := by
  dsimp only [t109389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148864_ok,t148865_ok,t148866_ok,t148867_ok]
  decide +kernel
def t109388 : CertTree := (.branch false t148860 [(2,t148861),(6,t148862),(8,t148863)])
theorem t109388_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,0,7,0,6,4] [] [] t109388 = true := by
  dsimp only [t109388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148860_ok,t148861_ok,t148862_ok,t148863_ok]
  decide +kernel
def t109387 : CertTree := (.branch false t148856 [(2,t148857),(4,t148858),(6,t148859)])
theorem t109387_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,0,7,9,6,4] [] [] t109387 = true := by
  dsimp only [t109387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148856_ok,t148857_ok,t148858_ok,t148859_ok]
  decide +kernel
def t109386 : CertTree := (.branch false t148852 [(2,t148853),(4,t148854),(8,t148855)])
theorem t109386_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,7,0,6,4] [] [] t109386 = true := by
  dsimp only [t109386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148852_ok,t148853_ok,t148854_ok,t148855_ok]
  decide +kernel
def t109385 : CertTree := (.branch false t148848 [(2,t148849),(6,t148850),(8,t148851)])
theorem t109385_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,7,0,6,4] [] [] t109385 = true := by
  dsimp only [t109385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148848_ok,t148849_ok,t148850_ok,t148851_ok]
  decide +kernel
def t109384 : CertTree := (.branch false t148844 [(2,t148845),(4,t148846),(7,t148847)])
theorem t109384_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,7,0,8,6,4] [] [] t109384 = true := by
  dsimp only [t109384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148844_ok,t148845_ok,t148846_ok,t148847_ok]
  decide +kernel
def t109383 : CertTree := (.branch false t148840 [(2,t148841),(3,t148842),(8,t148843)])
theorem t109383_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,7,8,0,6,4] [] [] t109383 = true := by
  dsimp only [t109383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148840_ok,t148841_ok,t148842_ok,t148843_ok]
  decide +kernel
def t109382 : CertTree := (.branch false t148836 [(2,t148837),(4,t148838),(8,t148839)])
theorem t109382_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,7,8,0,6,4] [] [] t109382 = true := by
  dsimp only [t109382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148836_ok,t148837_ok,t148838_ok,t148839_ok]
  decide +kernel
def t109381 : CertTree := (.branch false t148832 [(2,t148833),(3,t148834),(7,t148835)])
theorem t109381_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,7,0,9,6,4] [] [] t109381 = true := by
  dsimp only [t109381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148832_ok,t148833_ok,t148834_ok,t148835_ok]
  decide +kernel
def t109380 : CertTree := (.branch false t148828 [(2,t148829),(3,t148830),(8,t148831)])
theorem t109380_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,7,9,0,6,4] [] [] t109380 = true := by
  dsimp only [t109380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148828_ok,t148829_ok,t148830_ok,t148831_ok]
  decide +kernel
def t109379 : CertTree := (.branch false t148824 [(2,t148825),(7,t148826),(8,t148827)])
theorem t109379_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,7,0,0,6,4] [] [] t109379 = true := by
  dsimp only [t109379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148824_ok,t148825_ok,t148826_ok,t148827_ok]
  decide +kernel
def t109378 : CertTree := (.branch false t148820 [(2,t148821),(4,t148822),(7,t148823)])
theorem t109378_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,7,0,9,6,4] [] [] t109378 = true := by
  dsimp only [t109378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148820_ok,t148821_ok,t148822_ok,t148823_ok]
  decide +kernel
def t109377 : CertTree := (.branch false t148816 [(2,t148817),(4,t148818),(8,t148819)])
theorem t109377_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,7,9,0,6,4] [] [] t109377 = true := by
  dsimp only [t109377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148816_ok,t148817_ok,t148818_ok,t148819_ok]
  decide +kernel
def t109376 : CertTree := (.branch false t148812 [(2,t148813),(7,t148814),(8,t148815)])
theorem t109376_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,7,0,0,6,4] [] [] t109376 = true := by
  dsimp only [t109376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148812_ok,t148813_ok,t148814_ok,t148815_ok]
  decide +kernel
def t71794 : CertTree := (.conflictDup 6 8 8 10)
theorem t71794_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,9,8,6,4] [] [] t71794 = true := by
  decide +kernel
def t71793 : CertTree := (.conflictDup 5 7 8 10)
theorem t71793_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,5,0,8,6,4] [] [] t71793 = true := by
  decide +kernel
def t71792 : CertTree := (.advance 9 11 t109579)
theorem t71792_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,5,0,8,6,4] [] [] t71792 = true := by
  dsimp only [t71792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109579_ok]
  decide +kernel
def t71791 : CertTree := (.conflictDup 1 3 9 11)
theorem t71791_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,5,0,8,6,4] [] [] t71791 = true := by
  decide +kernel
def t71790 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t71790_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,0,8,6,4] [9] [] t71790 = true := by
  decide +kernel
def t71789 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71789_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,8,9,6,4] [] [] t71789 = true := by
  decide +kernel
def t71788 : CertTree := (.advance 9 11 t109578)
theorem t71788_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,5,8,0,6,4] [] [] t71788 = true := by
  dsimp only [t71788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109578_ok]
  decide +kernel
def t71787 : CertTree := (.advance 9 11 t109577)
theorem t71787_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,5,8,0,6,4] [] [] t71787 = true := by
  dsimp only [t71787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109577_ok]
  decide +kernel
def t71786 : CertTree := (.conflictDup 1 3 9 11)
theorem t71786_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,5,8,0,6,4] [] [] t71786 = true := by
  decide +kernel
def t71785 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71785_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,8,0,6,4] [9] [] t71785 = true := by
  decide +kernel
def t71784 : CertTree := (.advance 9 11 t109576)
theorem t71784_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,0,9,6,4] [] [] t71784 = true := by
  dsimp only [t71784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109576_ok]
  decide +kernel
def t71783 : CertTree := (.advance 9 11 t109575)
theorem t71783_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,9,0,6,4] [] [] t71783 = true := by
  dsimp only [t71783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109575_ok]
  decide +kernel
def t71782 : CertTree := (.advance 9 11 t109574)
theorem t71782_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,5,0,0,6,4] [] [] t71782 = true := by
  dsimp only [t71782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109574_ok]
  decide +kernel
def t71781 : CertTree := (.conflictDup 1 3 9 11)
theorem t71781_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,5,0,0,6,4] [] [] t71781 = true := by
  decide +kernel
def t71780 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71780_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,0,0,6,4] [9] [] t71780 = true := by
  decide +kernel
def t71779 : CertTree := (.conflictDup 3 5 8 10)
theorem t71779_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,0,9,6,4] [] [] t71779 = true := by
  decide +kernel
def t71778 : CertTree := (.advance 9 11 t109573)
theorem t71778_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,9,0,6,4] [] [] t71778 = true := by
  dsimp only [t71778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109573_ok]
  decide +kernel
def t71777 : CertTree := (.advance 9 11 t109572)
theorem t71777_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,5,0,0,6,4] [] [] t71777 = true := by
  dsimp only [t71777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109572_ok]
  decide +kernel
def t71776 : CertTree := (.conflictDup 1 3 9 11)
theorem t71776_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,5,0,0,6,4] [] [] t71776 = true := by
  decide +kernel
def t71775 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71775_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,0,0,6,4] [9] [] t71775 = true := by
  decide +kernel
def t71548 : CertTree := (.conflictDup 6 8 8 11)
theorem t71548_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,9,8,7,6,4] [] [] t71548 = true := by
  decide +kernel
def t71547 : CertTree := (.advance 9 11 t109397)
theorem t71547_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,0,8,7,6,4] [] [] t71547 = true := by
  dsimp only [t71547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109397_ok]
  decide +kernel
def t71546 : CertTree := (.advance 9 11 t109396)
theorem t71546_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,0,8,7,6,4] [] [] t71546 = true := by
  dsimp only [t71546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109396_ok]
  decide +kernel
def t71545 : CertTree := (.conflictDup 1 3 9 11)
theorem t71545_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,0,8,7,6,4] [] [] t71545 = true := by
  decide +kernel
def t71544 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71544_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,0,8,7,6,4] [9] [] t71544 = true := by
  decide +kernel
def t71543 : CertTree := (.advance 9 11 t109395)
theorem t71543_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,9,7,6,4] [] [] t71543 = true := by
  dsimp only [t71543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109395_ok]
  decide +kernel
def t71542 : CertTree := (.advance 9 11 t109394)
theorem t71542_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,0,7,6,4] [] [] t71542 = true := by
  dsimp only [t71542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109394_ok]
  decide +kernel
def t71541 : CertTree := (.conflictDup 3 5 8 11)
theorem t71541_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,0,7,6,4] [] [] t71541 = true := by
  decide +kernel
def t71540 : CertTree := (.conflictDup 1 3 9 11)
theorem t71540_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,0,7,6,4] [] [] t71540 = true := by
  decide +kernel
def t71539 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t71539_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,0,7,6,4] [9] [] t71539 = true := by
  decide +kernel
def t71538 : CertTree := (.conflictDup 5 7 8 10)
theorem t71538_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,9,7,8,6,4] [] [] t71538 = true := by
  decide +kernel
def t71537 : CertTree := (.conflictDup 4 6 8 10)
theorem t71537_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,0,7,8,6,4] [] [] t71537 = true := by
  decide +kernel
def t71536 : CertTree := (.advance 9 11 t109393)
theorem t71536_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,0,7,8,6,4] [] [] t71536 = true := by
  dsimp only [t71536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109393_ok]
  decide +kernel
def t71535 : CertTree := (.conflictDup 1 3 9 11)
theorem t71535_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,0,7,8,6,4] [] [] t71535 = true := by
  decide +kernel
def t71534 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71534_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,0,7,8,6,4] [9] [] t71534 = true := by
  decide +kernel
def t71533 : CertTree := (.conflictDup 6 8 8 10)
theorem t71533_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,7,9,6,4] [] [] t71533 = true := by
  decide +kernel
def t71532 : CertTree := (.advance 9 11 t109392)
theorem t71532_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,8,7,0,6,4] [] [] t71532 = true := by
  dsimp only [t71532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109392_ok]
  decide +kernel
def t71531 : CertTree := (.advance 9 11 t109391)
theorem t71531_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,8,7,0,6,4] [] [] t71531 = true := by
  dsimp only [t71531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109391_ok]
  decide +kernel
def t71530 : CertTree := (.conflictDup 1 3 9 11)
theorem t71530_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,8,7,0,6,4] [] [] t71530 = true := by
  decide +kernel
def t71529 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71529_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,7,0,6,4] [9] [] t71529 = true := by
  decide +kernel
def t71528 : CertTree := (.advance 9 11 t109390)
theorem t71528_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,7,9,6,4] [] [] t71528 = true := by
  dsimp only [t71528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109390_ok]
  decide +kernel
def t71527 : CertTree := (.advance 9 11 t109389)
theorem t71527_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,9,7,0,6,4] [] [] t71527 = true := by
  dsimp only [t71527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109389_ok]
  decide +kernel
def t71526 : CertTree := (.advance 9 11 t109388)
theorem t71526_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,0,7,0,6,4] [] [] t71526 = true := by
  dsimp only [t71526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109388_ok]
  decide +kernel
def t71525 : CertTree := (.conflictDup 1 3 9 11)
theorem t71525_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,0,7,0,6,4] [] [] t71525 = true := by
  decide +kernel
def t71524 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71524_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,7,0,6,4] [9] [] t71524 = true := by
  decide +kernel
def t71523 : CertTree := (.advance 9 11 t109387)
theorem t71523_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,7,9,6,4] [] [] t71523 = true := by
  dsimp only [t71523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109387_ok]
  decide +kernel
def t71522 : CertTree := (.advance 9 11 t109386)
theorem t71522_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,7,0,6,4] [] [] t71522 = true := by
  dsimp only [t71522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109386_ok]
  decide +kernel
def t71521 : CertTree := (.advance 9 11 t109385)
theorem t71521_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,7,0,6,4] [] [] t71521 = true := by
  dsimp only [t71521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109385_ok]
  decide +kernel
def t71520 : CertTree := (.conflictDup 1 3 9 11)
theorem t71520_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,7,0,6,4] [] [] t71520 = true := by
  decide +kernel
def t71519 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71519_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,7,0,6,4] [9] [] t71519 = true := by
  decide +kernel
def t71518 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t71518_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,7,9,8,6,4] [] [] t71518 = true := by
  decide +kernel
def t71517 : CertTree := (.conflictDup 4 6 8 10)
theorem t71517_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,7,0,8,6,4] [] [] t71517 = true := by
  decide +kernel
def t71516 : CertTree := (.advance 9 11 t109384)
theorem t71516_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,7,0,8,6,4] [] [] t71516 = true := by
  dsimp only [t71516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109384_ok]
  decide +kernel
def t71515 : CertTree := (.conflictDup 1 3 9 11)
theorem t71515_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,7,0,8,6,4] [] [] t71515 = true := by
  decide +kernel
def t71514 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t71514_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,7,0,8,6,4] [9] [] t71514 = true := by
  decide +kernel
def t71513 : CertTree := (.conflictDup 6 8 8 10)
theorem t71513_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,7,8,9,6,4] [] [] t71513 = true := by
  decide +kernel
def t71512 : CertTree := (.advance 9 11 t109383)
theorem t71512_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,7,8,0,6,4] [] [] t71512 = true := by
  dsimp only [t71512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109383_ok]
  decide +kernel
def t71511 : CertTree := (.advance 9 11 t109382)
theorem t71511_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,7,8,0,6,4] [] [] t71511 = true := by
  dsimp only [t71511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109382_ok]
  decide +kernel
def t71510 : CertTree := (.conflictDup 1 3 9 11)
theorem t71510_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,7,8,0,6,4] [] [] t71510 = true := by
  decide +kernel
def t71509 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71509_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,7,8,0,6,4] [9] [] t71509 = true := by
  decide +kernel
def t71508 : CertTree := (.advance 9 11 t109381)
theorem t71508_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,0,9,6,4] [] [] t71508 = true := by
  dsimp only [t71508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109381_ok]
  decide +kernel
def t71507 : CertTree := (.advance 9 11 t109380)
theorem t71507_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,9,0,6,4] [] [] t71507 = true := by
  dsimp only [t71507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109380_ok]
  decide +kernel
def t71506 : CertTree := (.advance 9 11 t109379)
theorem t71506_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,7,0,0,6,4] [] [] t71506 = true := by
  dsimp only [t71506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109379_ok]
  decide +kernel
def t71505 : CertTree := (.conflictDup 1 3 9 11)
theorem t71505_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,7,0,0,6,4] [] [] t71505 = true := by
  decide +kernel
def t71504 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71504_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,0,0,6,4] [9] [] t71504 = true := by
  decide +kernel
def t71503 : CertTree := (.advance 9 11 t109378)
theorem t71503_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,0,9,6,4] [] [] t71503 = true := by
  dsimp only [t71503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109378_ok]
  decide +kernel
def t71502 : CertTree := (.advance 9 11 t109377)
theorem t71502_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,9,0,6,4] [] [] t71502 = true := by
  dsimp only [t71502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109377_ok]
  decide +kernel
def t71501 : CertTree := (.advance 9 11 t109376)
theorem t71501_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,7,0,0,6,4] [] [] t71501 = true := by
  dsimp only [t71501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109376_ok]
  decide +kernel
def t71500 : CertTree := (.conflictDup 1 3 9 11)
theorem t71500_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,7,0,0,6,4] [] [] t71500 = true := by
  decide +kernel
def t71499 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71499_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,0,0,6,4] [9] [] t71499 = true := by
  decide +kernel
def t38535 : CertTree := (.branch false t71790 [(2,t71791),(4,t71792),(5,t71793),(7,t71794)])
theorem t38535_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,0,8,6,4] [] [] t38535 = true := by
  dsimp only [t38535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71790_ok,t71791_ok,t71792_ok,t71793_ok,t71794_ok]
  decide +kernel
def t38534 : CertTree := (.branch false t71785 [(2,t71786),(4,t71787),(5,t71788),(8,t71789)])
theorem t38534_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,8,0,6,4] [] [] t38534 = true := by
  dsimp only [t38534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71785_ok,t71786_ok,t71787_ok,t71788_ok,t71789_ok]
  decide +kernel
def t38533 : CertTree := (.branch false t71780 [(2,t71781),(4,t71782),(7,t71783),(8,t71784)])
theorem t38533_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,5,0,0,6,4] [] [] t38533 = true := by
  dsimp only [t38533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71780_ok,t71781_ok,t71782_ok,t71783_ok,t71784_ok]
  decide +kernel
def t38532 : CertTree := (.branch false t71775 [(2,t71776),(5,t71777),(7,t71778),(8,t71779)])
theorem t38532_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,5,0,0,6,4] [] [] t38532 = true := by
  dsimp only [t38532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71775_ok,t71776_ok,t71777_ok,t71778_ok,t71779_ok]
  decide +kernel
def t38531 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t38531_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,5,0,0,6,4] [] [] t38531 = true := by
  decide +kernel
def t38530 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t38530_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,0,0,6,4] [8] [] t38530 = true := by
  decide +kernel
def t38403 : CertTree := (.branch false t71544 [(2,t71545),(3,t71546),(4,t71547),(6,t71548)])
theorem t38403_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,8,7,6,4] [] [] t38403 = true := by
  dsimp only [t38403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71544_ok,t71545_ok,t71546_ok,t71547_ok,t71548_ok]
  decide +kernel
def t38402 : CertTree := (.conflictDup 5 7 8 10)
theorem t38402_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,0,7,6,4] [] [] t38402 = true := by
  decide +kernel
def t38401 : CertTree := (.conflictDup 4 6 8 10)
theorem t38401_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,0,7,6,4] [] [] t38401 = true := by
  decide +kernel
def t38400 : CertTree := (.branch false t71539 [(2,t71540),(4,t71541),(6,t71542),(7,t71543)])
theorem t38400_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,0,7,6,4] [] [] t38400 = true := by
  dsimp only [t38400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71539_ok,t71540_ok,t71541_ok,t71542_ok,t71543_ok]
  decide +kernel
def t38399 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t38399_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,0,7,6,4] [] [] t38399 = true := by
  decide +kernel
def t38398 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t38398_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,0,7,6,4] [8] [] t38398 = true := by
  decide +kernel
def t38397 : CertTree := (.branch false t71534 [(2,t71535),(3,t71536),(4,t71537),(6,t71538)])
theorem t38397_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,7,8,6,4] [] [] t38397 = true := by
  dsimp only [t38397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71534_ok,t71535_ok,t71536_ok,t71537_ok,t71538_ok]
  decide +kernel
def t38396 : CertTree := (.branch false t71529 [(2,t71530),(3,t71531),(4,t71532),(8,t71533)])
theorem t38396_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,7,0,6,4] [] [] t38396 = true := by
  dsimp only [t38396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71529_ok,t71530_ok,t71531_ok,t71532_ok,t71533_ok]
  decide +kernel
def t38395 : CertTree := (.branch false t71524 [(2,t71525),(3,t71526),(6,t71527),(8,t71528)])
theorem t38395_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,7,0,6,4] [] [] t38395 = true := by
  dsimp only [t38395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71524_ok,t71525_ok,t71526_ok,t71527_ok,t71528_ok]
  decide +kernel
def t38394 : CertTree := (.branch false t71519 [(2,t71520),(4,t71521),(6,t71522),(8,t71523)])
theorem t38394_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,7,0,6,4] [] [] t38394 = true := by
  dsimp only [t38394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71519_ok,t71520_ok,t71521_ok,t71522_ok,t71523_ok]
  decide +kernel
def t38393 : CertTree := (.dual 8 [(1,p 0xb94941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x4a521ce71a2108),(1,p 0x1ce7162108)] [])
theorem t38393_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,7,0,6,4] [] [] t38393 = true := by
  decide +kernel
def t38392 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t38392_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,7,0,6,4] [8] [] t38392 = true := by
  decide +kernel
def t38391 : CertTree := (.branch false t71514 [(2,t71515),(3,t71516),(4,t71517),(7,t71518)])
theorem t38391_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,0,8,6,4] [] [] t38391 = true := by
  dsimp only [t38391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71514_ok,t71515_ok,t71516_ok,t71517_ok,t71518_ok]
  decide +kernel
def t38390 : CertTree := (.branch false t71509 [(2,t71510),(3,t71511),(4,t71512),(8,t71513)])
theorem t38390_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,8,0,6,4] [] [] t38390 = true := by
  dsimp only [t38390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71509_ok,t71510_ok,t71511_ok,t71512_ok,t71513_ok]
  decide +kernel
def t38389 : CertTree := (.branch false t71504 [(2,t71505),(3,t71506),(7,t71507),(8,t71508)])
theorem t38389_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,7,0,0,6,4] [] [] t38389 = true := by
  dsimp only [t38389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71504_ok,t71505_ok,t71506_ok,t71507_ok,t71508_ok]
  decide +kernel
def t38388 : CertTree := (.branch false t71499 [(2,t71500),(4,t71501),(7,t71502),(8,t71503)])
theorem t38388_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,7,0,0,6,4] [] [] t38388 = true := by
  dsimp only [t38388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71499_ok,t71500_ok,t71501_ok,t71502_ok,t71503_ok]
  decide +kernel
def t38387 : CertTree := (.dual 10001 [(1667,p 0xaa6420e2106162108),(3333,p 0x132108162108),(1667,p 0x2529162108),(3333,p 0x162108)] [])
theorem t38387_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,7,0,0,6,4] [] [] t38387 = true := by
  decide +kernel
def t38386 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t38386_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,0,0,6,4] [8] [] t38386 = true := by
  decide +kernel
def t19206 : CertTree := (.branch false t38530 [(2,t38531),(4,t38532),(5,t38533),(7,t38534),(8,t38535)])
theorem t19206_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,5,0,0,6,4] [] [] t19206 = true := by
  dsimp only [t19206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38530_ok,t38531_ok,t38532_ok,t38533_ok,t38534_ok,t38535_ok]
  decide +kernel
def t19205 : CertTree := (.conflictDup 0 3 9 11)
theorem t19205_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,5,0,0,6,4] [] [] t19205 = true := by
  decide +kernel
def t19204 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19204_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,0,6,4] [7] [] t19204 = true := by
  decide +kernel
def t19168 : CertTree := (.branch false t38398 [(2,t38399),(3,t38400),(4,t38401),(6,t38402),(7,t38403)])
theorem t19168_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,7,6,4] [] [] t19168 = true := by
  dsimp only [t19168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38398_ok,t38399_ok,t38400_ok,t38401_ok,t38402_ok,t38403_ok]
  decide +kernel
def t19167 : CertTree := (.branch false t38392 [(2,t38393),(3,t38394),(4,t38395),(6,t38396),(8,t38397)])
theorem t19167_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,7,0,6,4] [] [] t19167 = true := by
  dsimp only [t19167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38392_ok,t38393_ok,t38394_ok,t38395_ok,t38396_ok,t38397_ok]
  decide +kernel
def t19166 : CertTree := (.branch false t38386 [(2,t38387),(3,t38388),(4,t38389),(7,t38390),(8,t38391)])
theorem t19166_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,7,0,0,6,4] [] [] t19166 = true := by
  dsimp only [t19166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38386_ok,t38387_ok,t38388_ok,t38389_ok,t38390_ok,t38391_ok]
  decide +kernel
end Pure12L85
