import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208726 : CertTree := (.conflictDup 1 4 7 11)
theorem t208726_ok : checkTreeNode 12 85 16 [1,3,15,10,8,6,13,12,9,2,5] [] [] t208726 = true := by
  decide +kernel
def t208725 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208725_ok : checkTreeNode 12 85 16 [1,3,0,10,8,6,13,12,9,2,5] [15] [] t208725 = true := by
  decide +kernel
def t203184 : CertTree := (.branch false t208725 [(2,t208726)])
theorem t203184_ok : checkTreeNode 12 85 15 [1,3,0,10,8,6,13,12,9,2,5] [] [] t203184 = true := by
  dsimp only [t203184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208725_ok,t208726_ok]
  decide +kernel
def t190393 : CertTree := (.conflictDup 3 5 7 10)
theorem t190393_ok : checkTreeNode 12 85 14 [1,3,0,10,13,6,8,12,9,2,5] [] [] t190393 = true := by
  decide +kernel
def t190392 : CertTree := (.conflictDup 1 3 8 11)
theorem t190392_ok : checkTreeNode 12 85 14 [1,3,13,10,0,6,8,12,9,2,5] [] [] t190392 = true := by
  decide +kernel
def t190391 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190391_ok : checkTreeNode 12 85 14 [1,3,0,10,0,6,8,12,9,2,5] [13] [] t190391 = true := by
  decide +kernel
def t190390 : CertTree := (.conflictDup 3 5 7 9)
theorem t190390_ok : checkTreeNode 12 85 14 [1,3,0,10,12,6,8,13,9,2,5] [] [] t190390 = true := by
  decide +kernel
def t190389 : CertTree := (.conflictDup 1 3 8 11)
theorem t190389_ok : checkTreeNode 12 85 14 [1,3,13,10,12,6,8,0,9,2,5] [] [] t190389 = true := by
  decide +kernel
def t190388 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190388_ok : checkTreeNode 12 85 14 [1,3,0,10,12,6,8,0,9,2,5] [13] [] t190388 = true := by
  decide +kernel
def t190387 : CertTree := (.conflictDup 4 7 7 9)
theorem t190387_ok : checkTreeNode 12 85 14 [1,3,0,11,9,6,8,13,10,2,5] [] [] t190387 = true := by
  decide +kernel
def t190386 : CertTree := (.conflictDup 0 3 8 11)
theorem t190386_ok : checkTreeNode 12 85 14 [1,3,13,11,9,6,8,0,10,2,5] [] [] t190386 = true := by
  decide +kernel
def t190385 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190385_ok : checkTreeNode 12 85 14 [1,3,0,11,9,6,8,0,10,2,5] [13] [] t190385 = true := by
  decide +kernel
def t190384 : CertTree := (.conflictDup 3 6 7 11)
theorem t190384_ok : checkTreeNode 12 85 14 [1,3,0,9,13,6,8,11,10,2,5] [] [] t190384 = true := by
  decide +kernel
def t190383 : CertTree := (.conflictDup 0 3 8 11)
theorem t190383_ok : checkTreeNode 12 85 14 [1,3,13,9,0,6,8,11,10,2,5] [] [] t190383 = true := by
  decide +kernel
def t190382 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190382_ok : checkTreeNode 12 85 14 [1,3,0,9,0,6,8,11,10,2,5] [13] [] t190382 = true := by
  decide +kernel
def t190381 : CertTree := (.advance 4 6 t203184)
theorem t190381_ok : checkTreeNode 12 85 14 [1,3,0,10,8,6,13,12,9,2,5] [] [] t190381 = true := by
  dsimp only [t190381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203184_ok]
  decide +kernel
def t190380 : CertTree := (.conflictDup 1 3 8 11)
theorem t190380_ok : checkTreeNode 12 85 14 [1,3,13,10,8,6,0,12,9,2,5] [] [] t190380 = true := by
  decide +kernel
def t190379 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t190379_ok : checkTreeNode 12 85 14 [1,3,0,10,8,6,0,12,9,2,5] [13] [] t190379 = true := by
  decide +kernel
def t190378 : CertTree := (.conflictDup 3 6 7 10)
theorem t190378_ok : checkTreeNode 12 85 14 [1,3,0,11,8,6,9,13,10,2,5] [] [] t190378 = true := by
  decide +kernel
def t190377 : CertTree := (.conflictDup 0 3 8 11)
theorem t190377_ok : checkTreeNode 12 85 14 [1,3,13,11,8,6,9,0,10,2,5] [] [] t190377 = true := by
  decide +kernel
def t190376 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190376_ok : checkTreeNode 12 85 14 [1,3,0,11,8,6,9,0,10,2,5] [13] [] t190376 = true := by
  decide +kernel
def t190375 : CertTree := (.conflictDup 3 5 7 10)
theorem t190375_ok : checkTreeNode 12 85 14 [1,3,0,8,13,6,12,10,9,2,5] [] [] t190375 = true := by
  decide +kernel
def t190374 : CertTree := (.conflictDup 1 3 8 11)
theorem t190374_ok : checkTreeNode 12 85 14 [1,3,13,8,0,6,12,10,9,2,5] [] [] t190374 = true := by
  decide +kernel
def t190373 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190373_ok : checkTreeNode 12 85 14 [1,3,0,8,0,6,12,10,9,2,5] [13] [] t190373 = true := by
  decide +kernel
def t190372 : CertTree := (.conflictDup 2 4 7 9)
theorem t190372_ok : checkTreeNode 12 85 14 [1,3,13,8,10,6,11,9,12,2,5] [] [] t190372 = true := by
  decide +kernel
def t190371 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t190371_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,11,9,12,2,5] [13] [] t190371 = true := by
  decide +kernel
def t190370 : CertTree := (.conflictDup 4 7 7 11)
theorem t190370_ok : checkTreeNode 12 85 14 [1,3,0,8,13,6,9,11,10,2,5] [] [] t190370 = true := by
  decide +kernel
def t190369 : CertTree := (.conflictDup 0 3 8 11)
theorem t190369_ok : checkTreeNode 12 85 14 [1,3,13,8,0,6,9,11,10,2,5] [] [] t190369 = true := by
  decide +kernel
def t190368 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190368_ok : checkTreeNode 12 85 14 [1,3,0,8,0,6,9,11,10,2,5] [13] [] t190368 = true := by
  decide +kernel
def t164874 : CertTree := (.branch false t190391 [(2,t190392),(4,t190393)])
theorem t164874_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,8,12,9,2,5] [] [] t164874 = true := by
  dsimp only [t164874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190391_ok,t190392_ok,t190393_ok]
  decide +kernel
def t164873 : CertTree := (.branch false t190388 [(2,t190389),(7,t190390)])
theorem t164873_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,8,0,9,2,5] [] [] t164873 = true := by
  dsimp only [t164873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190388_ok,t190389_ok,t190390_ok]
  decide +kernel
def t164872 : CertTree := (.conflictDup 0 3 8 11)
theorem t164872_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,8,0,9,2,5] [] [] t164872 = true := by
  decide +kernel
def t164871 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164871_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,8,0,9,2,5] [12] [] t164871 = true := by
  decide +kernel
def t164870 : CertTree := (.conflictDup 3 5 7 10)
theorem t164870_ok : checkTreeNode 12 85 13 [1,3,0,12,10,6,8,9,11,2,5] [] [] t164870 = true := by
  decide +kernel
def t164869 : CertTree := (.conflictDup 0 3 4 6)
theorem t164869_ok : checkTreeNode 12 85 13 [1,3,12,0,10,6,8,9,11,2,5] [] [] t164869 = true := by
  decide +kernel
def t164868 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t164868_ok : checkTreeNode 12 85 13 [1,3,0,0,10,6,8,9,11,2,5] [12] [] t164868 = true := by
  decide +kernel
def t164867 : CertTree := (.conflictDup 5 7 8 10)
theorem t164867_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,9,12,2,5] [] [] t164867 = true := by
  decide +kernel
def t164866 : CertTree := (.conflictDup 2 4 5 8)
theorem t164866_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,8,9,0,2,5] [] [] t164866 = true := by
  decide +kernel
def t164865 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164865_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,9,0,2,5] [12] [] t164865 = true := by
  decide +kernel
def t164864 : CertTree := (.conflictDup 4 6 8 11)
theorem t164864_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,8,9,11,2,5] [] [] t164864 = true := by
  decide +kernel
def t164863 : CertTree := (.conflictDup 2 4 7 10)
theorem t164863_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,8,9,11,2,5] [] [] t164863 = true := by
  decide +kernel
def t164862 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164862_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,8,9,11,2,5] [12] [] t164862 = true := by
  decide +kernel
def t164861 : CertTree := (.branch false t190385 [(2,t190386),(7,t190387)])
theorem t164861_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,8,0,10,2,5] [] [] t164861 = true := by
  dsimp only [t164861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190385_ok,t190386_ok,t190387_ok]
  decide +kernel
def t164860 : CertTree := (.conflictDup 5 7 8 10)
theorem t164860_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,8,10,12,2,5] [] [] t164860 = true := by
  decide +kernel
def t164859 : CertTree := (.conflictDup 2 4 4 7)
theorem t164859_ok : checkTreeNode 12 85 13 [1,3,12,11,9,6,8,10,0,2,5] [] [] t164859 = true := by
  decide +kernel
def t164858 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164858_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,8,10,0,2,5] [12] [] t164858 = true := by
  decide +kernel
def t164857 : CertTree := (.conflictDup 3 6 7 10)
theorem t164857_ok : checkTreeNode 12 85 13 [1,3,0,10,9,6,8,12,11,2,5] [] [] t164857 = true := by
  decide +kernel
def t164856 : CertTree := (.conflictDup 1 3 4 6)
theorem t164856_ok : checkTreeNode 12 85 13 [1,3,12,10,9,6,8,0,11,2,5] [] [] t164856 = true := by
  decide +kernel
def t164855 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164855_ok : checkTreeNode 12 85 13 [1,3,0,10,9,6,8,0,11,2,5] [12] [] t164855 = true := by
  decide +kernel
def t164854 : CertTree := (.branch false t190382 [(2,t190383),(4,t190384)])
theorem t164854_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,8,11,10,2,5] [] [] t164854 = true := by
  dsimp only [t164854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190382_ok,t190383_ok,t190384_ok]
  decide +kernel
def t164853 : CertTree := (.conflictDup 5 7 8 10)
theorem t164853_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,8,10,12,2,5] [] [] t164853 = true := by
  decide +kernel
def t164852 : CertTree := (.conflictDup 1 4 5 8)
theorem t164852_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,8,10,0,2,5] [] [] t164852 = true := by
  decide +kernel
def t164851 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164851_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,8,10,0,2,5] [12] [] t164851 = true := by
  decide +kernel
def t164850 : CertTree := (.conflictDup 3 6 7 10)
theorem t164850_ok : checkTreeNode 12 85 13 [1,3,0,9,10,6,8,12,11,2,5] [] [] t164850 = true := by
  decide +kernel
def t164849 : CertTree := (.conflictDup 1 4 4 7)
theorem t164849_ok : checkTreeNode 12 85 13 [1,3,12,9,10,6,8,0,11,2,5] [] [] t164849 = true := by
  decide +kernel
def t164848 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164848_ok : checkTreeNode 12 85 13 [1,3,0,9,10,6,8,0,11,2,5] [12] [] t164848 = true := by
  decide +kernel
def t164847 : CertTree := (.branch false t190379 [(2,t190380),(6,t190381)])
theorem t164847_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,0,12,9,2,5] [] [] t164847 = true := by
  dsimp only [t164847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190379_ok,t190380_ok,t190381_ok]
  decide +kernel
def t164846 : CertTree := (.conflictDup 3 5 5 7)
theorem t164846_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,12,0,9,2,5] [] [] t164846 = true := by
  decide +kernel
def t164845 : CertTree := (.conflictDup 0 3 8 11)
theorem t164845_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,0,0,9,2,5] [] [] t164845 = true := by
  decide +kernel
def t164844 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t164844_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,0,0,9,2,5] [12] [] t164844 = true := by
  decide +kernel
def t164843 : CertTree := (.conflictDup 3 5 7 9)
theorem t164843_ok : checkTreeNode 12 85 13 [1,3,0,12,8,6,10,9,11,2,5] [] [] t164843 = true := by
  decide +kernel
def t164842 : CertTree := (.conflictDup 0 3 5 7)
theorem t164842_ok : checkTreeNode 12 85 13 [1,3,12,0,8,6,10,9,11,2,5] [] [] t164842 = true := by
  decide +kernel
def t164841 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t164841_ok : checkTreeNode 12 85 13 [1,3,0,0,8,6,10,9,11,2,5] [12] [] t164841 = true := by
  decide +kernel
def t164840 : CertTree := (.conflictDup 4 6 8 10)
theorem t164840_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,9,12,2,5] [] [] t164840 = true := by
  decide +kernel
def t164839 : CertTree := (.conflictDup 0 4 5 8)
theorem t164839_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,11,9,0,2,5] [] [] t164839 = true := by
  decide +kernel
def t164838 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164838_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,9,0,2,5] [12] [] t164838 = true := by
  decide +kernel
def t164837 : CertTree := (.branch false t190376 [(2,t190377),(7,t190378)])
theorem t164837_ok : checkTreeNode 12 85 13 [1,3,0,11,8,6,9,0,10,2,5] [] [] t164837 = true := by
  dsimp only [t164837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190376_ok,t190377_ok,t190378_ok]
  decide +kernel
def t164836 : CertTree := (.conflictDup 4 6 8 10)
theorem t164836_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,9,11,12,2,5] [] [] t164836 = true := by
  decide +kernel
def t164835 : CertTree := (.conflictDup 0 4 5 8)
theorem t164835_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,9,11,0,2,5] [] [] t164835 = true := by
  decide +kernel
def t164834 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164834_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,9,11,0,2,5] [12] [] t164834 = true := by
  decide +kernel
def t164833 : CertTree := (.conflictDup 3 6 7 9)
theorem t164833_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,10,12,11,2,5] [] [] t164833 = true := by
  decide +kernel
def t164832 : CertTree := (.conflictDup 0 3 5 7)
theorem t164832_ok : checkTreeNode 12 85 13 [1,3,12,9,8,6,10,0,11,2,5] [] [] t164832 = true := by
  decide +kernel
def t164831 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164831_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,10,0,11,2,5] [12] [] t164831 = true := by
  decide +kernel
def t164830 : CertTree := (.conflictDup 4 6 8 10)
theorem t164830_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,10,11,12,2,5] [] [] t164830 = true := by
  decide +kernel
def t164829 : CertTree := (.conflictDup 2 4 6 8)
theorem t164829_ok : checkTreeNode 12 85 13 [1,3,12,9,8,6,10,11,0,2,5] [] [] t164829 = true := by
  decide +kernel
def t164828 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164828_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,10,11,0,2,5] [12] [] t164828 = true := by
  decide +kernel
def t164827 : CertTree := (.branch false t190373 [(2,t190374),(4,t190375)])
theorem t164827_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,12,10,9,2,5] [] [] t164827 = true := by
  dsimp only [t164827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190373_ok,t190374_ok,t190375_ok]
  decide +kernel
def t164826 : CertTree := (.conflictDup 3 6 7 11)
theorem t164826_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,0,10,9,2,5] [] [] t164826 = true := by
  decide +kernel
def t164825 : CertTree := (.conflictDup 0 3 8 11)
theorem t164825_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,0,10,9,2,5] [] [] t164825 = true := by
  decide +kernel
def t164824 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164824_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,0,10,9,2,5] [12] [] t164824 = true := by
  decide +kernel
def t164823 : CertTree := (.conflictDup 4 6 8 11)
theorem t164823_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,10,9,11,2,5] [] [] t164823 = true := by
  decide +kernel
def t164822 : CertTree := (.conflictDup 2 4 7 9)
theorem t164822_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,10,9,11,2,5] [] [] t164822 = true := by
  decide +kernel
def t164821 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164821_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,10,9,11,2,5] [12] [] t164821 = true := by
  decide +kernel
def t164820 : CertTree := (.branch false t190371 [(2,t190372)])
theorem t164820_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,11,9,12,2,5] [] [] t164820 = true := by
  dsimp only [t164820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190371_ok,t190372_ok]
  decide +kernel
def t164819 : CertTree := (.conflictDup 2 4 6 8)
theorem t164819_ok : checkTreeNode 12 85 13 [1,3,12,8,10,6,11,9,0,2,5] [] [] t164819 = true := by
  decide +kernel
def t164818 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164818_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,11,9,0,2,5] [12] [] t164818 = true := by
  decide +kernel
def t164817 : CertTree := (.conflictDup 2 4 8 11)
theorem t164817_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,0,9,12,2,5] [] [] t164817 = true := by
  decide +kernel
def t164816 : CertTree := (.conflictDup 3 5 5 7)
theorem t164816_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,12,9,0,2,5] [] [] t164816 = true := by
  decide +kernel
def t164815 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164815_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,0,9,0,2,5] [12] [] t164815 = true := by
  decide +kernel
def t164814 : CertTree := (.conflictDup 0 3 8 10)
theorem t164814_ok : checkTreeNode 12 85 13 [1,3,10,8,0,6,11,9,12,2,5] [] [] t164814 = true := by
  decide +kernel
def t164813 : CertTree := (.conflictDup 3 5 6 8)
theorem t164813_ok : checkTreeNode 12 85 13 [1,3,10,8,12,6,11,9,0,2,5] [] [] t164813 = true := by
  decide +kernel
def t164812 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t164812_ok : checkTreeNode 12 85 13 [1,3,10,8,0,6,11,9,0,2,5] [12] [] t164812 = true := by
  decide +kernel
def t164811 : CertTree := (.conflictDup 3 5 8 11)
theorem t164811_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,0,9,12,2,5] [] [] t164811 = true := by
  decide +kernel
def t164810 : CertTree := (.conflictDup 1 4 6 8)
theorem t164810_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,12,9,0,2,5] [] [] t164810 = true := by
  decide +kernel
def t164809 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164809_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,0,9,0,2,5] [12] [] t164809 = true := by
  decide +kernel
def t164808 : CertTree := (.branch false t190368 [(2,t190369),(4,t190370)])
theorem t164808_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,9,11,10,2,5] [] [] t164808 = true := by
  dsimp only [t164808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190368_ok,t190369_ok,t190370_ok]
  decide +kernel
def t164807 : CertTree := (.conflictDup 4 6 8 11)
theorem t164807_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,9,10,11,2,5] [] [] t164807 = true := by
  decide +kernel
def t164806 : CertTree := (.conflictDup 1 4 7 10)
theorem t164806_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,9,10,11,2,5] [] [] t164806 = true := by
  decide +kernel
def t164805 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164805_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,9,10,11,2,5] [12] [] t164805 = true := by
  decide +kernel
def t164804 : CertTree := (.conflictDup 4 7 7 10)
theorem t164804_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,9,11,12,2,5] [] [] t164804 = true := by
  decide +kernel
def t164803 : CertTree := (.conflictDup 2 4 6 8)
theorem t164803_ok : checkTreeNode 12 85 13 [1,3,12,8,10,6,9,11,0,2,5] [] [] t164803 = true := by
  decide +kernel
def t164802 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164802_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,9,11,0,2,5] [12] [] t164802 = true := by
  decide +kernel
def t164801 : CertTree := (.conflictDup 4 7 7 10)
theorem t164801_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,10,12,11,2,5] [] [] t164801 = true := by
  decide +kernel
def t164800 : CertTree := (.conflictDup 0 3 5 7)
theorem t164800_ok : checkTreeNode 12 85 13 [1,3,12,8,9,6,10,0,11,2,5] [] [] t164800 = true := by
  decide +kernel
def t164799 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164799_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,10,0,11,2,5] [12] [] t164799 = true := by
  decide +kernel
def t164798 : CertTree := (.conflictDup 4 7 7 10)
theorem t164798_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,10,11,12,2,5] [] [] t164798 = true := by
  decide +kernel
def t164797 : CertTree := (.conflictDup 0 3 5 7)
theorem t164797_ok : checkTreeNode 12 85 13 [1,3,12,8,9,6,10,11,0,2,5] [] [] t164797 = true := by
  decide +kernel
def t164796 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164796_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,10,11,0,2,5] [12] [] t164796 = true := by
  decide +kernel
def t127973 : CertTree := (.branch false t164871 [(2,t164872),(4,t164873),(7,t164874)])
theorem t127973_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,0,9,2,5] [] [] t127973 = true := by
  dsimp only [t127973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164871_ok,t164872_ok,t164873_ok,t164874_ok]
  decide +kernel
def t127972 : CertTree := (.branch false t164868 [(2,t164869),(3,t164870)])
theorem t127972_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,9,11,2,5] [] [] t127972 = true := by
  dsimp only [t127972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164868_ok,t164869_ok,t164870_ok]
  decide +kernel
def t127971 : CertTree := (.branch false t164865 [(2,t164866),(8,t164867)])
theorem t127971_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,8,9,0,2,5] [] [] t127971 = true := by
  dsimp only [t127971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164865_ok,t164866_ok,t164867_ok]
  decide +kernel
def t127970 : CertTree := (.conflictDup 1 3 5 7)
theorem t127970_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,8,9,0,2,5] [] [] t127970 = true := by
  decide +kernel
def t127969 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127969_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,9,0,2,5] [11] [] t127969 = true := by
  decide +kernel
def t127968 : CertTree := (.branch false t164862 [(2,t164863),(4,t164864)])
theorem t127968_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,9,11,2,5] [] [] t127968 = true := by
  dsimp only [t127968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164862_ok,t164863_ok,t164864_ok]
  decide +kernel
def t127967 : CertTree := (.conflictDup 4 6 6 8)
theorem t127967_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,8,9,0,2,5] [] [] t127967 = true := by
  decide +kernel
def t127966 : CertTree := (.conflictDup 1 3 5 7)
theorem t127966_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,8,9,0,2,5] [] [] t127966 = true := by
  decide +kernel
def t127965 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127965_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,9,0,2,5] [11] [] t127965 = true := by
  decide +kernel
def t127964 : CertTree := (.conflictDup 4 7 7 10)
theorem t127964_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,8,11,10,2,5] [] [] t127964 = true := by
  decide +kernel
def t127963 : CertTree := (.advance 8 10 t164861)
theorem t127963_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,8,0,10,2,5] [] [] t127963 = true := by
  dsimp only [t127963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164861_ok]
  decide +kernel
def t127962 : CertTree := (.conflictDup 1 3 5 7)
theorem t127962_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,8,0,10,2,5] [] [] t127962 = true := by
  decide +kernel
def t127961 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t127961_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,8,0,10,2,5] [11] [] t127961 = true := by
  decide +kernel
def t127960 : CertTree := (.conflictDup 6 8 8 11)
theorem t127960_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,8,10,11,2,5] [] [] t127960 = true := by
  decide +kernel
def t127959 : CertTree := (.branch false t164858 [(2,t164859),(8,t164860)])
theorem t127959_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,8,10,0,2,5] [] [] t127959 = true := by
  dsimp only [t127959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164858_ok,t164859_ok,t164860_ok]
  decide +kernel
def t127958 : CertTree := (.conflictDup 1 3 5 7)
theorem t127958_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,8,10,0,2,5] [] [] t127958 = true := by
  decide +kernel
def t127957 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127957_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,8,10,0,2,5] [11] [] t127957 = true := by
  decide +kernel
def t127956 : CertTree := (.branch false t164855 [(2,t164856),(7,t164857)])
theorem t127956_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,8,0,11,2,5] [] [] t127956 = true := by
  dsimp only [t127956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164855_ok,t164856_ok,t164857_ok]
  decide +kernel
def t127955 : CertTree := (.conflictDup 3 5 6 8)
theorem t127955_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,8,11,0,2,5] [] [] t127955 = true := by
  decide +kernel
def t127954 : CertTree := (.conflictDup 1 3 5 7)
theorem t127954_ok : checkTreeNode 12 85 12 [1,3,11,10,9,6,8,0,0,2,5] [] [] t127954 = true := by
  decide +kernel
def t127953 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127953_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,8,0,0,2,5] [11] [] t127953 = true := by
  decide +kernel
def t127952 : CertTree := (.advance 8 10 t164854)
theorem t127952_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,11,10,2,5] [] [] t127952 = true := by
  dsimp only [t127952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164854_ok]
  decide +kernel
def t127951 : CertTree := (.conflictDup 4 6 8 11)
theorem t127951_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,8,0,10,2,5] [] [] t127951 = true := by
  decide +kernel
def t127950 : CertTree := (.conflictDup 1 3 5 7)
theorem t127950_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,8,0,10,2,5] [] [] t127950 = true := by
  decide +kernel
def t127949 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t127949_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,0,10,2,5] [11] [] t127949 = true := by
  decide +kernel
def t127948 : CertTree := (.conflictDup 6 8 8 11)
theorem t127948_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,10,11,2,5] [] [] t127948 = true := by
  decide +kernel
def t127947 : CertTree := (.branch false t164851 [(2,t164852),(8,t164853)])
theorem t127947_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,8,10,0,2,5] [] [] t127947 = true := by
  dsimp only [t127947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164851_ok,t164852_ok,t164853_ok]
  decide +kernel
def t127946 : CertTree := (.conflictDup 0 4 5 8)
theorem t127946_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,8,10,0,2,5] [] [] t127946 = true := by
  decide +kernel
def t127945 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127945_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,10,0,2,5] [11] [] t127945 = true := by
  decide +kernel
def t127944 : CertTree := (.branch false t164848 [(2,t164849),(7,t164850)])
theorem t127944_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,8,0,11,2,5] [] [] t127944 = true := by
  dsimp only [t127944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164848_ok,t164849_ok,t164850_ok]
  decide +kernel
def t127943 : CertTree := (.conflictDup 3 5 6 8)
theorem t127943_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,8,11,0,2,5] [] [] t127943 = true := by
  decide +kernel
def t127942 : CertTree := (.conflictDup 1 3 5 7)
theorem t127942_ok : checkTreeNode 12 85 12 [1,3,11,9,10,6,8,0,0,2,5] [] [] t127942 = true := by
  decide +kernel
def t127941 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127941_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,8,0,0,2,5] [11] [] t127941 = true := by
  decide +kernel
def t127940 : CertTree := (.branch false t164844 [(2,t164845),(6,t164846),(7,t164847)])
theorem t127940_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,0,9,2,5] [] [] t127940 = true := by
  dsimp only [t127940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164844_ok,t164845_ok,t164846_ok,t164847_ok]
  decide +kernel
def t127939 : CertTree := (.conflictDup 5 7 8 11)
theorem t127939_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,11,9,10,2,5] [] [] t127939 = true := by
  decide +kernel
def t127938 : CertTree := (.conflictDup 3 5 7 9)
theorem t127938_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,0,9,10,2,5] [] [] t127938 = true := by
  decide +kernel
def t127937 : CertTree := (.conflictDup 1 3 4 6)
theorem t127937_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,0,9,10,2,5] [] [] t127937 = true := by
  decide +kernel
def t127936 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t127936_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,0,9,10,2,5] [11] [] t127936 = true := by
  decide +kernel
def t127935 : CertTree := (.branch false t164841 [(2,t164842),(3,t164843)])
theorem t127935_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,9,11,2,5] [] [] t127935 = true := by
  dsimp only [t127935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164841_ok,t164842_ok,t164843_ok]
  decide +kernel
def t127934 : CertTree := (.conflictDup 3 5 6 8)
theorem t127934_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,10,9,0,2,5] [] [] t127934 = true := by
  decide +kernel
def t127933 : CertTree := (.conflictDup 1 3 4 6)
theorem t127933_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,10,9,0,2,5] [] [] t127933 = true := by
  decide +kernel
def t127932 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127932_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,9,0,2,5] [11] [] t127932 = true := by
  decide +kernel
def t127931 : CertTree := (.conflictDup 3 5 8 11)
theorem t127931_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,9,11,2,5] [] [] t127931 = true := by
  decide +kernel
def t127930 : CertTree := (.branch false t164838 [(2,t164839),(8,t164840)])
theorem t127930_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,11,9,0,2,5] [] [] t127930 = true := by
  dsimp only [t127930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164838_ok,t164839_ok,t164840_ok]
  decide +kernel
def t127929 : CertTree := (.conflictDup 1 3 4 6)
theorem t127929_ok : checkTreeNode 12 85 12 [1,3,11,10,8,6,0,9,0,2,5] [] [] t127929 = true := by
  decide +kernel
def t127928 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127928_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,9,0,2,5] [11] [] t127928 = true := by
  decide +kernel
def t127927 : CertTree := (.conflictDup 4 7 7 10)
theorem t127927_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,9,11,10,2,5] [] [] t127927 = true := by
  decide +kernel
def t127926 : CertTree := (.advance 8 10 t164837)
theorem t127926_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,9,0,10,2,5] [] [] t127926 = true := by
  dsimp only [t127926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164837_ok]
  decide +kernel
def t127925 : CertTree := (.conflictDup 0 3 5 7)
theorem t127925_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,9,0,10,2,5] [] [] t127925 = true := by
  decide +kernel
def t127924 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t127924_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,9,0,10,2,5] [11] [] t127924 = true := by
  decide +kernel
def t127923 : CertTree := (.conflictDup 4 7 7 10)
theorem t127923_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,9,10,11,2,5] [] [] t127923 = true := by
  decide +kernel
def t127922 : CertTree := (.conflictDup 3 5 6 8)
theorem t127922_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,9,10,0,2,5] [] [] t127922 = true := by
  decide +kernel
def t127921 : CertTree := (.conflictDup 0 3 5 7)
theorem t127921_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,9,10,0,2,5] [] [] t127921 = true := by
  decide +kernel
def t127920 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127920_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,9,10,0,2,5] [11] [] t127920 = true := by
  decide +kernel
def t127919 : CertTree := (.conflictDup 3 5 8 11)
theorem t127919_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,9,0,11,2,5] [] [] t127919 = true := by
  decide +kernel
def t127918 : CertTree := (.branch false t164834 [(2,t164835),(8,t164836)])
theorem t127918_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,9,11,0,2,5] [] [] t127918 = true := by
  dsimp only [t127918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164834_ok,t164835_ok,t164836_ok]
  decide +kernel
def t127917 : CertTree := (.conflictDup 0 3 5 7)
theorem t127917_ok : checkTreeNode 12 85 12 [1,3,11,10,8,6,9,0,0,2,5] [] [] t127917 = true := by
  decide +kernel
def t127916 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127916_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,9,0,0,2,5] [11] [] t127916 = true := by
  decide +kernel
def t127915 : CertTree := (.conflictDup 3 6 7 10)
theorem t127915_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,0,10,11,2,5] [] [] t127915 = true := by
  decide +kernel
def t127914 : CertTree := (.conflictDup 3 5 5 7)
theorem t127914_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,11,10,0,2,5] [] [] t127914 = true := by
  decide +kernel
def t127913 : CertTree := (.conflictDup 1 3 4 6)
theorem t127913_ok : checkTreeNode 12 85 12 [1,3,11,9,8,6,0,10,0,2,5] [] [] t127913 = true := by
  decide +kernel
def t127912 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127912_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,0,10,0,2,5] [11] [] t127912 = true := by
  decide +kernel
def t127911 : CertTree := (.branch false t164831 [(2,t164832),(7,t164833)])
theorem t127911_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,10,0,11,2,5] [] [] t127911 = true := by
  dsimp only [t127911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164831_ok,t164832_ok,t164833_ok]
  decide +kernel
def t127910 : CertTree := (.branch false t164828 [(2,t164829),(8,t164830)])
theorem t127910_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,10,11,0,2,5] [] [] t127910 = true := by
  dsimp only [t127910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164828_ok,t164829_ok,t164830_ok]
  decide +kernel
def t127909 : CertTree := (.conflictDup 0 4 4 7)
theorem t127909_ok : checkTreeNode 12 85 12 [1,3,11,9,8,6,10,0,0,2,5] [] [] t127909 = true := by
  decide +kernel
def t127908 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127908_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,10,0,0,2,5] [11] [] t127908 = true := by
  decide +kernel
def t127907 : CertTree := (.branch false t164824 [(2,t164825),(4,t164826),(6,t164827)])
theorem t127907_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,0,10,9,2,5] [] [] t127907 = true := by
  dsimp only [t127907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164824_ok,t164825_ok,t164826_ok,t164827_ok]
  decide +kernel
def t127906 : CertTree := (.conflictDup 5 7 8 11)
theorem t127906_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,11,9,10,2,5] [] [] t127906 = true := by
  decide +kernel
def t127905 : CertTree := (.conflictDup 4 6 8 11)
theorem t127905_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,0,9,10,2,5] [] [] t127905 = true := by
  decide +kernel
def t127904 : CertTree := (.conflictDup 2 4 7 9)
theorem t127904_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,0,9,10,2,5] [] [] t127904 = true := by
  decide +kernel
def t127903 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127903_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,0,9,10,2,5] [11] [] t127903 = true := by
  decide +kernel
def t127902 : CertTree := (.branch false t164821 [(2,t164822),(4,t164823)])
theorem t127902_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,9,11,2,5] [] [] t127902 = true := by
  dsimp only [t127902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164821_ok,t164822_ok,t164823_ok]
  decide +kernel
def t127901 : CertTree := (.conflictDup 3 5 6 8)
theorem t127901_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,10,9,0,2,5] [] [] t127901 = true := by
  decide +kernel
def t127900 : CertTree := (.conflictDup 2 4 6 8)
theorem t127900_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,10,9,0,2,5] [] [] t127900 = true := by
  decide +kernel
def t127899 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127899_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,9,0,2,5] [11] [] t127899 = true := by
  decide +kernel
def t127898 : CertTree := (.conflictDup 3 5 8 11)
theorem t127898_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,9,11,2,5] [] [] t127898 = true := by
  decide +kernel
def t127897 : CertTree := (.branch false t164818 [(2,t164819),(8,t164820)])
theorem t127897_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,11,9,0,2,5] [] [] t127897 = true := by
  dsimp only [t127897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164818_ok,t164819_ok,t164820_ok]
  decide +kernel
def t127896 : CertTree := (.branch false t164815 [(6,t164816),(8,t164817)])
theorem t127896_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,0,9,0,2,5] [] [] t127896 = true := by
  dsimp only [t127896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164815_ok,t164816_ok,t164817_ok]
  decide +kernel
def t127895 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127895_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,9,0,2,5] [11] [] t127895 = true := by
  decide +kernel
def t127894 : CertTree := (.conflictDup 2 4 8 11)
theorem t127894_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,0,9,11,2,5] [] [] t127894 = true := by
  decide +kernel
def t127893 : CertTree := (.branch false t164812 [(4,t164813),(8,t164814)])
theorem t127893_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,11,9,0,2,5] [] [] t127893 = true := by
  dsimp only [t127893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164812_ok,t164813_ok,t164814_ok]
  decide +kernel
def t127892 : CertTree := (.branch false t164809 [(6,t164810),(8,t164811)])
theorem t127892_ok : checkTreeNode 12 85 12 [1,3,10,8,11,6,0,9,0,2,5] [] [] t127892 = true := by
  dsimp only [t127892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164809_ok,t164810_ok,t164811_ok]
  decide +kernel
def t127891 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t127891_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,0,9,0,2,5] [11] [] t127891 = true := by
  decide +kernel
def t127890 : CertTree := (.advance 8 10 t164808)
theorem t127890_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,9,11,10,2,5] [] [] t127890 = true := by
  dsimp only [t127890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164808_ok]
  decide +kernel
def t127889 : CertTree := (.conflictDup 4 6 8 11)
theorem t127889_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,9,0,10,2,5] [] [] t127889 = true := by
  decide +kernel
def t127888 : CertTree := (.conflictDup 0 3 5 7)
theorem t127888_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,9,0,10,2,5] [] [] t127888 = true := by
  decide +kernel
def t127887 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t127887_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,9,0,10,2,5] [11] [] t127887 = true := by
  decide +kernel
def t127886 : CertTree := (.branch false t164805 [(2,t164806),(4,t164807)])
theorem t127886_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,9,10,11,2,5] [] [] t127886 = true := by
  dsimp only [t127886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164805_ok,t164806_ok,t164807_ok]
  decide +kernel
def t127885 : CertTree := (.conflictDup 3 5 6 8)
theorem t127885_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,9,10,0,2,5] [] [] t127885 = true := by
  decide +kernel
def t127884 : CertTree := (.conflictDup 2 4 6 8)
theorem t127884_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,9,10,0,2,5] [] [] t127884 = true := by
  decide +kernel
def t127883 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127883_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,9,10,0,2,5] [11] [] t127883 = true := by
  decide +kernel
def t127882 : CertTree := (.conflictDup 3 5 8 11)
theorem t127882_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,9,0,11,2,5] [] [] t127882 = true := by
  decide +kernel
def t127881 : CertTree := (.branch false t164802 [(2,t164803),(8,t164804)])
theorem t127881_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,9,11,0,2,5] [] [] t127881 = true := by
  dsimp only [t127881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164802_ok,t164803_ok,t164804_ok]
  decide +kernel
def t127880 : CertTree := (.conflictDup 0 3 5 7)
theorem t127880_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,9,0,0,2,5] [] [] t127880 = true := by
  decide +kernel
def t127879 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127879_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,9,0,0,2,5] [11] [] t127879 = true := by
  decide +kernel
def t127878 : CertTree := (.conflictDup 3 6 7 10)
theorem t127878_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,0,10,11,2,5] [] [] t127878 = true := by
  decide +kernel
def t127877 : CertTree := (.conflictDup 3 5 5 7)
theorem t127877_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,11,10,0,2,5] [] [] t127877 = true := by
  decide +kernel
def t127876 : CertTree := (.conflictDup 0 3 4 6)
theorem t127876_ok : checkTreeNode 12 85 12 [1,3,11,8,9,6,0,10,0,2,5] [] [] t127876 = true := by
  decide +kernel
def t127875 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127875_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,0,10,0,2,5] [11] [] t127875 = true := by
  decide +kernel
def t127874 : CertTree := (.branch false t164799 [(2,t164800),(7,t164801)])
theorem t127874_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,10,0,11,2,5] [] [] t127874 = true := by
  dsimp only [t127874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164799_ok,t164800_ok,t164801_ok]
  decide +kernel
def t127873 : CertTree := (.branch false t164796 [(2,t164797),(8,t164798)])
theorem t127873_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,10,11,0,2,5] [] [] t127873 = true := by
  dsimp only [t127873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164796_ok,t164797_ok,t164798_ok]
  decide +kernel
def t127872 : CertTree := (.conflictDup 0 3 4 6)
theorem t127872_ok : checkTreeNode 12 85 12 [1,3,11,8,9,6,10,0,0,2,5] [] [] t127872 = true := by
  decide +kernel
def t127871 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127871_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,10,0,0,2,5] [11] [] t127871 = true := by
  decide +kernel
def t90706 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t90706_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,10,9,2,5] [] [] t90706 = true := by
  decide +kernel
def t90705 : CertTree := (.conflictDup 4 6 8 11)
theorem t90705_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,8,0,9,2,5] [] [] t90705 = true := by
  decide +kernel
def t90704 : CertTree := (.advance 8 10 t127973)
theorem t90704_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,8,0,9,2,5] [] [] t90704 = true := by
  dsimp only [t90704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127973_ok]
  decide +kernel
def t90703 : CertTree := (.conflictDup 0 3 5 7)
theorem t90703_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,8,0,9,2,5] [] [] t90703 = true := by
  decide +kernel
def t90702 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t90702_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,0,9,2,5] [10] [] t90702 = true := by
  decide +kernel
def t90701 : CertTree := (.conflictDup 6 8 8 11)
theorem t90701_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,9,10,2,5] [] [] t90701 = true := by
  decide +kernel
def t90700 : CertTree := (.branch false t127969 [(2,t127970),(3,t127971),(8,t127972)])
theorem t90700_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,8,9,0,2,5] [] [] t90700 = true := by
  dsimp only [t90700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127969_ok,t127970_ok,t127971_ok,t127972_ok]
  decide +kernel
def t90699 : CertTree := (.branch false t127965 [(2,t127966),(4,t127967),(8,t127968)])
theorem t90699_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,8,9,0,2,5] [] [] t90699 = true := by
  dsimp only [t90699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127965_ok,t127966_ok,t127967_ok,t127968_ok]
  decide +kernel
def t90698 : CertTree := (.conflictDup 0 3 5 7)
theorem t90698_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,8,9,0,2,5] [] [] t90698 = true := by
  decide +kernel
def t90697 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90697_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,9,0,2,5] [10] [] t90697 = true := by
  decide +kernel
def t90696 : CertTree := (.branch false t127961 [(2,t127962),(3,t127963),(7,t127964)])
theorem t90696_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,8,0,10,2,5] [] [] t90696 = true := by
  dsimp only [t90696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127961_ok,t127962_ok,t127963_ok,t127964_ok]
  decide +kernel
def t90695 : CertTree := (.branch false t127957 [(2,t127958),(3,t127959),(8,t127960)])
theorem t90695_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,8,10,0,2,5] [] [] t90695 = true := by
  dsimp only [t90695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127957_ok,t127958_ok,t127959_ok,t127960_ok]
  decide +kernel
def t90694 : CertTree := (.branch false t127953 [(2,t127954),(7,t127955),(8,t127956)])
theorem t90694_ok : checkTreeNode 12 85 11 [1,3,0,10,9,6,8,0,0,2,5] [] [] t90694 = true := by
  dsimp only [t90694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127953_ok,t127954_ok,t127955_ok,t127956_ok]
  decide +kernel
def t90693 : CertTree := (.conflictDup 0 3 5 7)
theorem t90693_ok : checkTreeNode 12 85 11 [1,3,10,0,9,6,8,0,0,2,5] [] [] t90693 = true := by
  decide +kernel
def t90692 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90692_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,8,0,0,2,5] [10] [] t90692 = true := by
  decide +kernel
def t90691 : CertTree := (.branch false t127949 [(2,t127950),(4,t127951),(7,t127952)])
theorem t90691_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,8,0,10,2,5] [] [] t90691 = true := by
  dsimp only [t90691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127949_ok,t127950_ok,t127951_ok,t127952_ok]
  decide +kernel
def t90690 : CertTree := (.branch false t127945 [(2,t127946),(4,t127947),(8,t127948)])
theorem t90690_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,8,10,0,2,5] [] [] t90690 = true := by
  dsimp only [t90690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127945_ok,t127946_ok,t127947_ok,t127948_ok]
  decide +kernel
def t90689 : CertTree := (.branch false t127941 [(2,t127942),(7,t127943),(8,t127944)])
theorem t90689_ok : checkTreeNode 12 85 11 [1,3,0,9,10,6,8,0,0,2,5] [] [] t90689 = true := by
  dsimp only [t90689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127941_ok,t127942_ok,t127943_ok,t127944_ok]
  decide +kernel
def t90688 : CertTree := (.conflictDup 0 3 5 7)
theorem t90688_ok : checkTreeNode 12 85 11 [1,3,10,9,0,6,8,0,0,2,5] [] [] t90688 = true := by
  decide +kernel
def t90687 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90687_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,8,0,0,2,5] [10] [] t90687 = true := by
  decide +kernel
def t90686 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t90686_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,10,9,2,5] [] [] t90686 = true := by
  decide +kernel
def t90685 : CertTree := (.conflictDup 5 7 8 11)
theorem t90685_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,10,0,9,2,5] [] [] t90685 = true := by
  decide +kernel
def t90684 : CertTree := (.advance 8 10 t127940)
theorem t90684_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,0,0,9,2,5] [] [] t90684 = true := by
  dsimp only [t90684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127940_ok]
  decide +kernel
def t90683 : CertTree := (.conflictDup 0 3 4 6)
theorem t90683_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,0,0,9,2,5] [] [] t90683 = true := by
  decide +kernel
def t90682 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t90682_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,0,9,2,5] [10] [] t90682 = true := by
  decide +kernel
def t90681 : CertTree := (.branch false t127936 [(2,t127937),(3,t127938),(6,t127939)])
theorem t90681_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,9,10,2,5] [] [] t90681 = true := by
  dsimp only [t90681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127936_ok,t127937_ok,t127938_ok,t127939_ok]
  decide +kernel
def t90680 : CertTree := (.branch false t127932 [(2,t127933),(3,t127934),(8,t127935)])
theorem t90680_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,10,9,0,2,5] [] [] t90680 = true := by
  dsimp only [t90680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127932_ok,t127933_ok,t127934_ok,t127935_ok]
  decide +kernel
def t90679 : CertTree := (.branch false t127928 [(2,t127929),(6,t127930),(8,t127931)])
theorem t90679_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,0,9,0,2,5] [] [] t90679 = true := by
  dsimp only [t90679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127928_ok,t127929_ok,t127930_ok,t127931_ok]
  decide +kernel
def t90678 : CertTree := (.conflictDup 0 3 4 6)
theorem t90678_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,0,9,0,2,5] [] [] t90678 = true := by
  decide +kernel
def t90677 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90677_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,9,0,2,5] [10] [] t90677 = true := by
  decide +kernel
def t90676 : CertTree := (.branch false t127924 [(2,t127925),(3,t127926),(7,t127927)])
theorem t90676_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,9,0,10,2,5] [] [] t90676 = true := by
  dsimp only [t90676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127924_ok,t127925_ok,t127926_ok,t127927_ok]
  decide +kernel
def t90675 : CertTree := (.branch false t127920 [(2,t127921),(3,t127922),(8,t127923)])
theorem t90675_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,9,10,0,2,5] [] [] t90675 = true := by
  dsimp only [t90675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127920_ok,t127921_ok,t127922_ok,t127923_ok]
  decide +kernel
def t90674 : CertTree := (.branch false t127916 [(2,t127917),(7,t127918),(8,t127919)])
theorem t90674_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,9,0,0,2,5] [] [] t90674 = true := by
  dsimp only [t90674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127916_ok,t127917_ok,t127918_ok,t127919_ok]
  decide +kernel
def t90673 : CertTree := (.conflictDup 0 3 4 6)
theorem t90673_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,9,0,0,2,5] [] [] t90673 = true := by
  decide +kernel
def t90672 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90672_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,9,0,0,2,5] [10] [] t90672 = true := by
  decide +kernel
def t90671 : CertTree := (.conflictDup 3 5 8 11)
theorem t90671_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,0,10,2,5] [] [] t90671 = true := by
  decide +kernel
def t90670 : CertTree := (.branch false t127912 [(2,t127913),(6,t127914),(8,t127915)])
theorem t90670_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,10,0,2,5] [] [] t90670 = true := by
  dsimp only [t90670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127912_ok,t127913_ok,t127914_ok,t127915_ok]
  decide +kernel
def t90669 : CertTree := (.branch false t127908 [(2,t127909),(7,t127910),(8,t127911)])
theorem t90669_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,10,0,0,2,5] [] [] t90669 = true := by
  dsimp only [t90669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127908_ok,t127909_ok,t127910_ok,t127911_ok]
  decide +kernel
def t90668 : CertTree := (.conflictDup 0 3 4 6)
theorem t90668_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,0,0,0,2,5] [] [] t90668 = true := by
  decide +kernel
def t90667 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90667_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,0,0,2,5] [10] [] t90667 = true := by
  decide +kernel
def t90666 : CertTree := (.advance 8 10 t127907)
theorem t90666_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,10,9,2,5] [] [] t90666 = true := by
  dsimp only [t90666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127907_ok]
  decide +kernel
def t90665 : CertTree := (.conflictDup 5 7 8 11)
theorem t90665_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,0,9,2,5] [] [] t90665 = true := by
  decide +kernel
def t90664 : CertTree := (.conflictDup 4 6 8 11)
theorem t90664_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,0,9,2,5] [] [] t90664 = true := by
  decide +kernel
def t90663 : CertTree := (.dual 10001 [(1667,p 0x55120e61a3148),(1666,p 0x113c7398314a)] [])
theorem t90663_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,0,9,2,5] [] [] t90663 = true := by
  decide +kernel
def t90662 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t90662_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,0,9,2,5] [10] [] t90662 = true := by
  decide +kernel
def t90661 : CertTree := (.branch false t127903 [(2,t127904),(4,t127905),(6,t127906)])
theorem t90661_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,9,10,2,5] [] [] t90661 = true := by
  dsimp only [t90661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127903_ok,t127904_ok,t127905_ok,t127906_ok]
  decide +kernel
def t90660 : CertTree := (.branch false t127899 [(2,t127900),(4,t127901),(8,t127902)])
theorem t90660_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,9,0,2,5] [] [] t90660 = true := by
  dsimp only [t90660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127899_ok,t127900_ok,t127901_ok,t127902_ok]
  decide +kernel
def t90659 : CertTree := (.branch false t127895 [(2,t127896),(6,t127897),(8,t127898)])
theorem t90659_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,9,0,2,5] [] [] t90659 = true := by
  dsimp only [t90659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127895_ok,t127896_ok,t127897_ok,t127898_ok]
  decide +kernel
def t90658 : CertTree := (.branch false t127891 [(4,t127892),(6,t127893),(8,t127894)])
theorem t90658_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,9,0,2,5] [] [] t90658 = true := by
  dsimp only [t90658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127891_ok,t127892_ok,t127893_ok,t127894_ok]
  decide +kernel
def t90657 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90657_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,9,0,2,5] [10] [] t90657 = true := by
  decide +kernel
def t90656 : CertTree := (.branch false t127887 [(2,t127888),(4,t127889),(7,t127890)])
theorem t90656_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,0,10,2,5] [] [] t90656 = true := by
  dsimp only [t90656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127887_ok,t127888_ok,t127889_ok,t127890_ok]
  decide +kernel
def t90655 : CertTree := (.branch false t127883 [(2,t127884),(4,t127885),(8,t127886)])
theorem t90655_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,10,0,2,5] [] [] t90655 = true := by
  dsimp only [t90655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127883_ok,t127884_ok,t127885_ok,t127886_ok]
  decide +kernel
def t90654 : CertTree := (.branch false t127879 [(2,t127880),(7,t127881),(8,t127882)])
theorem t90654_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,9,0,0,2,5] [] [] t90654 = true := by
  dsimp only [t90654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127879_ok,t127880_ok,t127881_ok,t127882_ok]
  decide +kernel
def t90653 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t90653_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,9,0,0,2,5] [] [] t90653 = true := by
  decide +kernel
def t90652 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90652_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,0,0,2,5] [10] [] t90652 = true := by
  decide +kernel
def t90651 : CertTree := (.conflictDup 3 5 8 11)
theorem t90651_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,0,10,2,5] [] [] t90651 = true := by
  decide +kernel
def t90650 : CertTree := (.branch false t127875 [(2,t127876),(6,t127877),(8,t127878)])
theorem t90650_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,10,0,2,5] [] [] t90650 = true := by
  dsimp only [t90650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127875_ok,t127876_ok,t127877_ok,t127878_ok]
  decide +kernel
def t90649 : CertTree := (.branch false t127871 [(2,t127872),(7,t127873),(8,t127874)])
theorem t90649_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,10,0,0,2,5] [] [] t90649 = true := by
  dsimp only [t90649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127871_ok,t127872_ok,t127873_ok,t127874_ok]
  decide +kernel
def t90648 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t90648_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,0,0,0,2,5] [] [] t90648 = true := by
  decide +kernel
def t90647 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90647_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,0,0,2,5] [10] [] t90647 = true := by
  decide +kernel
def t54503 : CertTree := (.branch false t90702 [(2,t90703),(3,t90704),(4,t90705),(7,t90706)])
theorem t54503_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,0,9,2,5] [] [] t54503 = true := by
  dsimp only [t54503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90702_ok,t90703_ok,t90704_ok,t90705_ok,t90706_ok]
  decide +kernel
def t54502 : CertTree := (.branch false t90697 [(2,t90698),(3,t90699),(4,t90700),(8,t90701)])
theorem t54502_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,9,0,2,5] [] [] t54502 = true := by
  dsimp only [t54502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90697_ok,t90698_ok,t90699_ok,t90700_ok,t90701_ok]
  decide +kernel
def t54501 : CertTree := (.branch false t90692 [(2,t90693),(3,t90694),(7,t90695),(8,t90696)])
theorem t54501_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,8,0,0,2,5] [] [] t54501 = true := by
  dsimp only [t54501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90692_ok,t90693_ok,t90694_ok,t90695_ok,t90696_ok]
  decide +kernel
def t54500 : CertTree := (.branch false t90687 [(2,t90688),(4,t90689),(7,t90690),(8,t90691)])
theorem t54500_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,8,0,0,2,5] [] [] t54500 = true := by
  dsimp only [t54500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90687_ok,t90688_ok,t90689_ok,t90690_ok,t90691_ok]
  decide +kernel
def t54499 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t54499_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,8,0,0,2,5] [] [] t54499 = true := by
  decide +kernel
def t54498 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t54498_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,0,0,2,5] [9] [] t54498 = true := by
  decide +kernel
def t54497 : CertTree := (.branch false t90682 [(2,t90683),(3,t90684),(6,t90685),(7,t90686)])
theorem t54497_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,0,9,2,5] [] [] t54497 = true := by
  dsimp only [t54497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90682_ok,t90683_ok,t90684_ok,t90685_ok,t90686_ok]
  decide +kernel
def t54496 : CertTree := (.branch false t90677 [(2,t90678),(3,t90679),(6,t90680),(8,t90681)])
theorem t54496_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,9,0,2,5] [] [] t54496 = true := by
  dsimp only [t54496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90677_ok,t90678_ok,t90679_ok,t90680_ok,t90681_ok]
  decide +kernel
def t54495 : CertTree := (.branch false t90672 [(2,t90673),(3,t90674),(7,t90675),(8,t90676)])
theorem t54495_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,9,0,0,2,5] [] [] t54495 = true := by
  dsimp only [t54495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90672_ok,t90673_ok,t90674_ok,t90675_ok,t90676_ok]
  decide +kernel
def t54494 : CertTree := (.branch false t90667 [(2,t90668),(6,t90669),(7,t90670),(8,t90671)])
theorem t54494_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,0,0,0,2,5] [] [] t54494 = true := by
  dsimp only [t54494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90667_ok,t90668_ok,t90669_ok,t90670_ok,t90671_ok]
  decide +kernel
def t54493 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t54493_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,0,0,0,2,5] [] [] t54493 = true := by
  decide +kernel
def t54492 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t54492_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,0,0,2,5] [9] [] t54492 = true := by
  decide +kernel
def t54491 : CertTree := (.branch false t90662 [(2,t90663),(4,t90664),(6,t90665),(7,t90666)])
theorem t54491_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,0,9,2,5] [] [] t54491 = true := by
  dsimp only [t54491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90662_ok,t90663_ok,t90664_ok,t90665_ok,t90666_ok]
  decide +kernel
def t54490 : CertTree := (.branch false t90657 [(2,t90658),(4,t90659),(6,t90660),(8,t90661)])
theorem t54490_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,9,0,2,5] [] [] t54490 = true := by
  dsimp only [t54490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90657_ok,t90658_ok,t90659_ok,t90660_ok,t90661_ok]
  decide +kernel
def t54489 : CertTree := (.branch false t90652 [(2,t90653),(4,t90654),(7,t90655),(8,t90656)])
theorem t54489_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,9,0,0,2,5] [] [] t54489 = true := by
  dsimp only [t54489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90652_ok,t90653_ok,t90654_ok,t90655_ok,t90656_ok]
  decide +kernel
def t54488 : CertTree := (.branch false t90647 [(2,t90648),(6,t90649),(7,t90650),(8,t90651)])
theorem t54488_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,0,0,0,2,5] [] [] t54488 = true := by
  dsimp only [t54488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90647_ok,t90648_ok,t90649_ok,t90650_ok,t90651_ok]
  decide +kernel
def t54487 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t54487_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,0,0,0,2,5] [] [] t54487 = true := by
  decide +kernel
def t54486 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54486_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,0,0,2,5] [9] [] t54486 = true := by
  decide +kernel
def t29065 : CertTree := (.branch false t54498 [(2,t54499),(3,t54500),(4,t54501),(7,t54502),(8,t54503)])
theorem t29065_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,0,0,2,5] [] [] t29065 = true := by
  dsimp only [t29065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54498_ok,t54499_ok,t54500_ok,t54501_ok,t54502_ok,t54503_ok]
  decide +kernel
def t29064 : CertTree := (.branch false t54492 [(2,t54493),(3,t54494),(6,t54495),(7,t54496),(8,t54497)])
theorem t29064_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,0,0,2,5] [] [] t29064 = true := by
  dsimp only [t29064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54492_ok,t54493_ok,t54494_ok,t54495_ok,t54496_ok,t54497_ok]
  decide +kernel
def t29063 : CertTree := (.branch false t54486 [(2,t54487),(4,t54488),(6,t54489),(7,t54490),(8,t54491)])
theorem t29063_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,0,0,2,5] [] [] t29063 = true := by
  dsimp only [t29063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54486_ok,t54487_ok,t54488_ok,t54489_ok,t54490_ok,t54491_ok]
  decide +kernel
end Pure12L85
