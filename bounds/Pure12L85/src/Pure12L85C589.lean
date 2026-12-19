import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211172 : CertTree := (.conflictDup 0 4 7 11)
theorem t211172_ok : checkTreeNode 12 85 19 [1,4,18,6,10,3,11,12,8,7,2] [] [] t211172 = true := by
  decide +kernel
def t211171 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211171_ok : checkTreeNode 12 85 19 [1,4,0,6,10,3,11,12,8,7,2] [18] [] t211171 = true := by
  decide +kernel
def t211034 : CertTree := (.branch false t211171 [(2,t211172)])
theorem t211034_ok : checkTreeNode 12 85 18 [1,4,0,6,10,3,11,12,8,7,2] [] [] t211034 = true := by
  dsimp only [t211034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211171_ok,t211172_ok]
  decide +kernel
def t210601 : CertTree := (.advance 8 11 t211034)
theorem t210601_ok : checkTreeNode 12 85 17 [1,4,0,6,10,3,11,12,8,7,2] [] [] t210601 = true := by
  dsimp only [t210601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211034_ok]
  decide +kernel
def t209389 : CertTree := (.advance 3 5 t210601)
theorem t209389_ok : checkTreeNode 12 85 16 [1,4,0,6,10,3,11,12,8,7,2] [] [] t209389 = true := by
  dsimp only [t209389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210601_ok]
  decide +kernel
def t209388 : CertTree := (.conflictDup 2 4 8 11)
theorem t209388_ok : checkTreeNode 12 85 16 [1,4,15,6,8,3,13,10,12,7,2] [] [] t209388 = true := by
  decide +kernel
def t209387 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209387_ok : checkTreeNode 12 85 16 [1,4,0,6,8,3,13,10,12,7,2] [15] [] t209387 = true := by
  decide +kernel
def t209386 : CertTree := (.conflictDup 6 8 8 10)
theorem t209386_ok : checkTreeNode 12 85 16 [1,4,0,6,8,3,10,12,15,7,2] [] [] t209386 = true := by
  decide +kernel
def t209385 : CertTree := (.conflictDup 1 4 5 8)
theorem t209385_ok : checkTreeNode 12 85 16 [1,4,15,6,8,3,10,12,0,7,2] [] [] t209385 = true := by
  decide +kernel
def t209384 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209384_ok : checkTreeNode 12 85 16 [1,4,0,6,8,3,10,12,0,7,2] [15] [] t209384 = true := by
  decide +kernel
def t209383 : CertTree := (.conflictDup 2 4 8 10)
theorem t209383_ok : checkTreeNode 12 85 16 [1,4,15,6,7,3,14,8,12,9,2] [] [] t209383 = true := by
  decide +kernel
def t209382 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209382_ok : checkTreeNode 12 85 16 [1,4,0,6,7,3,14,8,12,9,2] [15] [] t209382 = true := by
  decide +kernel
def t205417 : CertTree := (.advance 8 10 t209389)
theorem t205417_ok : checkTreeNode 12 85 15 [1,4,0,6,10,3,11,12,8,7,2] [] [] t205417 = true := by
  dsimp only [t205417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209389_ok]
  decide +kernel
def t205416 : CertTree := (.conflictDup 5 8 8 11)
theorem t205416_ok : checkTreeNode 12 85 15 [1,4,0,6,10,3,8,12,14,7,2] [] [] t205416 = true := by
  decide +kernel
def t205415 : CertTree := (.conflictDup 2 4 6 8)
theorem t205415_ok : checkTreeNode 12 85 15 [1,4,14,6,10,3,8,12,0,7,2] [] [] t205415 = true := by
  decide +kernel
def t205414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205414_ok : checkTreeNode 12 85 15 [1,4,0,6,10,3,8,12,0,7,2] [14] [] t205414 = true := by
  decide +kernel
def t205413 : CertTree := (.branch false t209387 [(2,t209388)])
theorem t205413_ok : checkTreeNode 12 85 15 [1,4,0,6,8,3,13,10,12,7,2] [] [] t205413 = true := by
  dsimp only [t205413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209387_ok,t209388_ok]
  decide +kernel
def t205412 : CertTree := (.branch false t209384 [(2,t209385),(8,t209386)])
theorem t205412_ok : checkTreeNode 12 85 15 [1,4,0,6,8,3,10,12,0,7,2] [] [] t205412 = true := by
  dsimp only [t205412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209384_ok,t209385_ok,t209386_ok]
  decide +kernel
def t205411 : CertTree := (.conflictDup 1 3 7 9)
theorem t205411_ok : checkTreeNode 12 85 15 [1,4,14,6,13,3,9,11,7,8,2] [] [] t205411 = true := by
  decide +kernel
def t205410 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205410_ok : checkTreeNode 12 85 15 [1,4,0,6,13,3,9,11,7,8,2] [14] [] t205410 = true := by
  decide +kernel
def t205409 : CertTree := (.conflictDup 5 7 8 10)
theorem t205409_ok : checkTreeNode 12 85 15 [1,4,0,6,7,3,14,12,8,9,2] [] [] t205409 = true := by
  decide +kernel
def t205408 : CertTree := (.conflictDup 0 3 8 11)
theorem t205408_ok : checkTreeNode 12 85 15 [1,4,14,6,7,3,0,12,8,9,2] [] [] t205408 = true := by
  decide +kernel
def t205407 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205407_ok : checkTreeNode 12 85 15 [1,4,0,6,7,3,0,12,8,9,2] [14] [] t205407 = true := by
  decide +kernel
def t205406 : CertTree := (.conflictDup 4 7 7 9)
theorem t205406_ok : checkTreeNode 12 85 15 [1,4,0,6,7,3,12,14,8,9,2] [] [] t205406 = true := by
  decide +kernel
def t205405 : CertTree := (.conflictDup 0 3 8 11)
theorem t205405_ok : checkTreeNode 12 85 15 [1,4,14,6,7,3,12,0,8,9,2] [] [] t205405 = true := by
  decide +kernel
def t205404 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205404_ok : checkTreeNode 12 85 15 [1,4,0,6,7,3,12,0,8,9,2] [14] [] t205404 = true := by
  decide +kernel
def t205403 : CertTree := (.branch false t209382 [(2,t209383)])
theorem t205403_ok : checkTreeNode 12 85 15 [1,4,0,6,7,3,14,8,12,9,2] [] [] t205403 = true := by
  dsimp only [t205403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209382_ok,t209383_ok]
  decide +kernel
def t205402 : CertTree := (.conflictDup 1 5 7 11)
theorem t205402_ok : checkTreeNode 12 85 15 [1,4,14,6,7,3,0,8,12,9,2] [] [] t205402 = true := by
  decide +kernel
def t205401 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205401_ok : checkTreeNode 12 85 15 [1,4,0,6,7,3,0,8,12,9,2] [14] [] t205401 = true := by
  decide +kernel
def t194939 : CertTree := (.advance 5 7 t205417)
theorem t194939_ok : checkTreeNode 12 85 14 [1,4,0,6,10,3,11,12,8,7,2] [] [] t194939 = true := by
  dsimp only [t194939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205417_ok]
  decide +kernel
def t194938 : CertTree := (.conflictDup 3 5 8 11)
theorem t194938_ok : checkTreeNode 12 85 14 [1,4,0,6,13,3,8,12,10,7,2] [] [] t194938 = true := by
  decide +kernel
def t194937 : CertTree := (.conflictDup 2 4 8 11)
theorem t194937_ok : checkTreeNode 12 85 14 [1,4,13,6,0,3,8,12,10,7,2] [] [] t194937 = true := by
  decide +kernel
def t194936 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194936_ok : checkTreeNode 12 85 14 [1,4,0,6,0,3,8,12,10,7,2] [13] [] t194936 = true := by
  decide +kernel
def t194935 : CertTree := (.conflictDup 4 7 7 9)
theorem t194935_ok : checkTreeNode 12 85 14 [1,4,0,6,12,3,8,13,10,7,2] [] [] t194935 = true := by
  decide +kernel
def t194934 : CertTree := (.conflictDup 2 4 8 11)
theorem t194934_ok : checkTreeNode 12 85 14 [1,4,13,6,12,3,8,0,10,7,2] [] [] t194934 = true := by
  decide +kernel
def t194933 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194933_ok : checkTreeNode 12 85 14 [1,4,0,6,12,3,8,0,10,7,2] [13] [] t194933 = true := by
  decide +kernel
def t194932 : CertTree := (.branch false t205414 [(2,t205415),(8,t205416)])
theorem t194932_ok : checkTreeNode 12 85 14 [1,4,0,6,10,3,8,12,0,7,2] [] [] t194932 = true := by
  dsimp only [t194932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205414_ok,t205415_ok,t205416_ok]
  decide +kernel
def t194931 : CertTree := (.advance 3 5 t205413)
theorem t194931_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,13,10,12,7,2] [] [] t194931 = true := by
  dsimp only [t194931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205413_ok]
  decide +kernel
def t194930 : CertTree := (.conflictDup 2 4 8 10)
theorem t194930_ok : checkTreeNode 12 85 14 [1,4,13,6,8,3,0,10,12,7,2] [] [] t194930 = true := by
  decide +kernel
def t194929 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194929_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,0,10,12,7,2] [13] [] t194929 = true := by
  decide +kernel
def t194928 : CertTree := (.conflictDup 6 8 8 11)
theorem t194928_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,12,10,13,7,2] [] [] t194928 = true := by
  decide +kernel
def t194927 : CertTree := (.conflictDup 1 4 4 7)
theorem t194927_ok : checkTreeNode 12 85 14 [1,4,13,6,8,3,12,10,0,7,2] [] [] t194927 = true := by
  decide +kernel
def t194926 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194926_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,12,10,0,7,2] [13] [] t194926 = true := by
  decide +kernel
def t194925 : CertTree := (.advance 3 5 t205412)
theorem t194925_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,10,12,0,7,2] [] [] t194925 = true := by
  dsimp only [t194925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205412_ok]
  decide +kernel
def t194924 : CertTree := (.branch false t205410 [(2,t205411)])
theorem t194924_ok : checkTreeNode 12 85 14 [1,4,0,6,13,3,9,11,7,8,2] [] [] t194924 = true := by
  dsimp only [t194924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205410_ok,t205411_ok]
  decide +kernel
def t194923 : CertTree := (.conflictDup 1 3 8 11)
theorem t194923_ok : checkTreeNode 12 85 14 [1,4,13,6,0,3,9,11,7,8,2] [] [] t194923 = true := by
  decide +kernel
def t194922 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194922_ok : checkTreeNode 12 85 14 [1,4,0,6,0,3,9,11,7,8,2] [13] [] t194922 = true := by
  decide +kernel
def t194921 : CertTree := (.conflictDup 4 7 8 11)
theorem t194921_ok : checkTreeNode 12 85 14 [1,4,0,6,11,3,9,7,13,8,2] [] [] t194921 = true := by
  decide +kernel
def t194920 : CertTree := (.conflictDup 2 4 5 8)
theorem t194920_ok : checkTreeNode 12 85 14 [1,4,13,6,11,3,9,7,0,8,2] [] [] t194920 = true := by
  decide +kernel
def t194919 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194919_ok : checkTreeNode 12 85 14 [1,4,0,6,11,3,9,7,0,8,2] [13] [] t194919 = true := by
  decide +kernel
def t194918 : CertTree := (.conflictDup 5 7 7 9)
theorem t194918_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,13,7,9,10,2] [] [] t194918 = true := by
  decide +kernel
def t194917 : CertTree := (.conflictDup 2 4 8 10)
theorem t194917_ok : checkTreeNode 12 85 14 [1,4,13,6,8,3,0,7,9,10,2] [] [] t194917 = true := by
  decide +kernel
def t194916 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194916_ok : checkTreeNode 12 85 14 [1,4,0,6,8,3,0,7,9,10,2] [13] [] t194916 = true := by
  decide +kernel
def t194915 : CertTree := (.conflictDup 3 6 7 9)
theorem t194915_ok : checkTreeNode 12 85 14 [1,4,0,6,12,3,7,13,8,9,2] [] [] t194915 = true := by
  decide +kernel
def t194914 : CertTree := (.conflictDup 2 4 8 11)
theorem t194914_ok : checkTreeNode 12 85 14 [1,4,13,6,12,3,7,0,8,9,2] [] [] t194914 = true := by
  decide +kernel
def t194913 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194913_ok : checkTreeNode 12 85 14 [1,4,0,6,12,3,7,0,8,9,2] [13] [] t194913 = true := by
  decide +kernel
def t194912 : CertTree := (.conflictDup 4 7 8 11)
theorem t194912_ok : checkTreeNode 12 85 14 [1,4,0,6,13,3,7,8,12,9,2] [] [] t194912 = true := by
  decide +kernel
def t194911 : CertTree := (.conflictDup 1 4 8 11)
theorem t194911_ok : checkTreeNode 12 85 14 [1,4,13,6,0,3,7,8,12,9,2] [] [] t194911 = true := by
  decide +kernel
def t194910 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194910_ok : checkTreeNode 12 85 14 [1,4,0,6,0,3,7,8,12,9,2] [13] [] t194910 = true := by
  decide +kernel
def t194909 : CertTree := (.branch false t205407 [(2,t205408),(6,t205409)])
theorem t194909_ok : checkTreeNode 12 85 14 [1,4,0,6,7,3,0,12,8,9,2] [] [] t194909 = true := by
  dsimp only [t194909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205407_ok,t205408_ok,t205409_ok]
  decide +kernel
def t194908 : CertTree := (.branch false t205404 [(2,t205405),(7,t205406)])
theorem t194908_ok : checkTreeNode 12 85 14 [1,4,0,6,7,3,12,0,8,9,2] [] [] t194908 = true := by
  dsimp only [t194908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205404_ok,t205405_ok,t205406_ok]
  decide +kernel
def t194907 : CertTree := (.branch false t205401 [(2,t205402),(6,t205403)])
theorem t194907_ok : checkTreeNode 12 85 14 [1,4,0,6,7,3,0,8,12,9,2] [] [] t194907 = true := by
  dsimp only [t194907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205401_ok,t205402_ok,t205403_ok]
  decide +kernel
def t173682 : CertTree := (.conflictDup 4 6 8 10)
theorem t173682_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,11,10,8,7,2] [] [] t173682 = true := by
  decide +kernel
def t173681 : CertTree := (.conflictDup 0 3 8 11)
theorem t173681_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,11,10,8,7,2] [] [] t173681 = true := by
  decide +kernel
def t173680 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173680_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,11,10,8,7,2] [12] [] t173680 = true := by
  decide +kernel
def t173679 : CertTree := (.conflictDup 4 6 8 10)
theorem t173679_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,10,11,8,7,2] [] [] t173679 = true := by
  decide +kernel
def t173678 : CertTree := (.conflictDup 0 3 8 11)
theorem t173678_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,10,11,8,7,2] [] [] t173678 = true := by
  decide +kernel
def t173677 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173677_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,10,11,8,7,2] [12] [] t173677 = true := by
  decide +kernel
def t173676 : CertTree := (.advance 4 6 t194939)
theorem t173676_ok : checkTreeNode 12 85 13 [1,4,0,6,10,3,11,12,8,7,2] [] [] t173676 = true := by
  dsimp only [t173676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194939_ok]
  decide +kernel
def t173675 : CertTree := (.conflictDup 0 3 8 11)
theorem t173675_ok : checkTreeNode 12 85 13 [1,4,12,6,10,3,11,0,8,7,2] [] [] t173675 = true := by
  decide +kernel
def t173674 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t173674_ok : checkTreeNode 12 85 13 [1,4,0,6,10,3,11,0,8,7,2] [12] [] t173674 = true := by
  decide +kernel
def t173673 : CertTree := (.conflictDup 5 8 8 11)
theorem t173673_ok : checkTreeNode 12 85 13 [1,4,0,6,11,3,10,8,12,7,2] [] [] t173673 = true := by
  decide +kernel
def t173672 : CertTree := (.conflictDup 2 4 6 8)
theorem t173672_ok : checkTreeNode 12 85 13 [1,4,12,6,11,3,10,8,0,7,2] [] [] t173672 = true := by
  decide +kernel
def t173671 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t173671_ok : checkTreeNode 12 85 13 [1,4,0,6,11,3,10,8,0,7,2] [12] [] t173671 = true := by
  decide +kernel
def t173670 : CertTree := (.branch false t194936 [(2,t194937),(4,t194938)])
theorem t173670_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,8,12,10,7,2] [] [] t173670 = true := by
  dsimp only [t173670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194936_ok,t194937_ok,t194938_ok]
  decide +kernel
def t173669 : CertTree := (.branch false t194933 [(2,t194934),(7,t194935)])
theorem t173669_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,8,0,10,7,2] [] [] t173669 = true := by
  dsimp only [t173669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194933_ok,t194934_ok,t194935_ok]
  decide +kernel
def t173668 : CertTree := (.conflictDup 0 3 8 10)
theorem t173668_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,8,0,10,7,2] [] [] t173668 = true := by
  decide +kernel
def t173667 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173667_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,8,0,10,7,2] [12] [] t173667 = true := by
  decide +kernel
def t173666 : CertTree := (.conflictDup 5 8 8 11)
theorem t173666_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,8,10,12,7,2] [] [] t173666 = true := by
  decide +kernel
def t173665 : CertTree := (.conflictDup 3 5 6 8)
theorem t173665_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,8,10,0,7,2] [] [] t173665 = true := by
  decide +kernel
def t173664 : CertTree := (.conflictDup 2 4 6 8)
theorem t173664_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,8,10,0,7,2] [] [] t173664 = true := by
  decide +kernel
def t173663 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173663_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,8,10,0,7,2] [12] [] t173663 = true := by
  decide +kernel
def t173662 : CertTree := (.conflictDup 4 7 8 11)
theorem t173662_ok : checkTreeNode 12 85 13 [1,4,0,6,10,3,8,0,12,7,2] [] [] t173662 = true := by
  decide +kernel
def t173661 : CertTree := (.advance 4 6 t194932)
theorem t173661_ok : checkTreeNode 12 85 13 [1,4,0,6,10,3,8,12,0,7,2] [] [] t173661 = true := by
  dsimp only [t173661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194932_ok]
  decide +kernel
def t173660 : CertTree := (.conflictDup 1 3 3 5)
theorem t173660_ok : checkTreeNode 12 85 13 [1,4,12,6,10,3,8,0,0,7,2] [] [] t173660 = true := by
  decide +kernel
def t173659 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173659_ok : checkTreeNode 12 85 13 [1,4,0,6,10,3,8,0,0,7,2] [12] [] t173659 = true := by
  decide +kernel
def t173658 : CertTree := (.branch false t194929 [(2,t194930),(6,t194931)])
theorem t173658_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,0,10,12,7,2] [] [] t173658 = true := by
  dsimp only [t173658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194929_ok,t194930_ok,t194931_ok]
  decide +kernel
def t173657 : CertTree := (.branch false t194926 [(2,t194927),(8,t194928)])
theorem t173657_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,12,10,0,7,2] [] [] t173657 = true := by
  dsimp only [t173657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194926_ok,t194927_ok,t194928_ok]
  decide +kernel
def t173656 : CertTree := (.conflictDup 0 3 3 6)
theorem t173656_ok : checkTreeNode 12 85 13 [1,4,12,6,8,3,0,10,0,7,2] [] [] t173656 = true := by
  decide +kernel
def t173655 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173655_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,0,10,0,7,2] [12] [] t173655 = true := by
  decide +kernel
def t173654 : CertTree := (.conflictDup 4 7 8 11)
theorem t173654_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,10,0,12,7,2] [] [] t173654 = true := by
  decide +kernel
def t173653 : CertTree := (.advance 5 7 t194925)
theorem t173653_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,10,12,0,7,2] [] [] t173653 = true := by
  dsimp only [t173653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194925_ok]
  decide +kernel
def t173652 : CertTree := (.conflictDup 0 3 3 6)
theorem t173652_ok : checkTreeNode 12 85 13 [1,4,12,6,8,3,10,0,0,7,2] [] [] t173652 = true := by
  decide +kernel
def t173651 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173651_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,10,0,0,7,2] [12] [] t173651 = true := by
  decide +kernel
def t173650 : CertTree := (.conflictDup 4 6 8 10)
theorem t173650_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,11,9,7,8,2] [] [] t173650 = true := by
  decide +kernel
def t173649 : CertTree := (.conflictDup 0 3 8 11)
theorem t173649_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,11,9,7,8,2] [] [] t173649 = true := by
  decide +kernel
def t173648 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173648_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,11,9,7,8,2] [12] [] t173648 = true := by
  decide +kernel
def t173647 : CertTree := (.branch false t194922 [(2,t194923),(4,t194924)])
theorem t173647_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,9,11,7,8,2] [] [] t173647 = true := by
  dsimp only [t173647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194922_ok,t194923_ok,t194924_ok]
  decide +kernel
def t173646 : CertTree := (.conflictDup 4 7 7 11)
theorem t173646_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,11,7,9,8,2] [] [] t173646 = true := by
  decide +kernel
def t173645 : CertTree := (.conflictDup 0 3 8 10)
theorem t173645_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,11,7,9,8,2] [] [] t173645 = true := by
  decide +kernel
def t173644 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173644_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,11,7,9,8,2] [12] [] t173644 = true := by
  decide +kernel
def t173643 : CertTree := (.branch false t194919 [(2,t194920),(8,t194921)])
theorem t173643_ok : checkTreeNode 12 85 13 [1,4,0,6,11,3,9,7,0,8,2] [] [] t173643 = true := by
  dsimp only [t173643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194919_ok,t194920_ok,t194921_ok]
  decide +kernel
def t173642 : CertTree := (.branch false t194916 [(2,t194917),(6,t194918)])
theorem t173642_ok : checkTreeNode 12 85 13 [1,4,0,6,8,3,0,7,9,10,2] [] [] t173642 = true := by
  dsimp only [t173642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194916_ok,t194917_ok,t194918_ok]
  decide +kernel
def t173641 : CertTree := (.conflictDup 6 8 8 11)
theorem t173641_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,7,12,8,9,2] [] [] t173641 = true := by
  decide +kernel
def t173640 : CertTree := (.branch false t194913 [(2,t194914),(7,t194915)])
theorem t173640_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,7,0,8,9,2] [] [] t173640 = true := by
  dsimp only [t173640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194913_ok,t194914_ok,t194915_ok]
  decide +kernel
def t173639 : CertTree := (.conflictDup 0 3 8 10)
theorem t173639_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,7,0,8,9,2] [] [] t173639 = true := by
  decide +kernel
def t173638 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173638_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,7,0,8,9,2] [12] [] t173638 = true := by
  decide +kernel
def t173637 : CertTree := (.branch false t194910 [(2,t194911),(4,t194912)])
theorem t173637_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,7,8,12,9,2] [] [] t173637 = true := by
  dsimp only [t173637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194910_ok,t194911_ok,t194912_ok]
  decide +kernel
def t173636 : CertTree := (.conflictDup 4 6 6 8)
theorem t173636_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,7,8,0,9,2] [] [] t173636 = true := by
  decide +kernel
def t173635 : CertTree := (.conflictDup 2 4 5 8)
theorem t173635_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,7,8,0,9,2] [] [] t173635 = true := by
  decide +kernel
def t173634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173634_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,7,8,0,9,2] [12] [] t173634 = true := by
  decide +kernel
def t173633 : CertTree := (.advance 3 5 t194909)
theorem t173633_ok : checkTreeNode 12 85 13 [1,4,0,6,7,3,0,12,8,9,2] [] [] t173633 = true := by
  dsimp only [t173633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194909_ok]
  decide +kernel
def t173632 : CertTree := (.advance 3 5 t194908)
theorem t173632_ok : checkTreeNode 12 85 13 [1,4,0,6,7,3,12,0,8,9,2] [] [] t173632 = true := by
  dsimp only [t173632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194908_ok]
  decide +kernel
def t173631 : CertTree := (.conflictDup 0 3 8 10)
theorem t173631_ok : checkTreeNode 12 85 13 [1,4,12,6,7,3,0,0,8,9,2] [] [] t173631 = true := by
  decide +kernel
def t173630 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t173630_ok : checkTreeNode 12 85 13 [1,4,0,6,7,3,0,0,8,9,2] [12] [] t173630 = true := by
  decide +kernel
def t173629 : CertTree := (.advance 3 5 t194907)
theorem t173629_ok : checkTreeNode 12 85 13 [1,4,0,6,7,3,0,8,12,9,2] [] [] t173629 = true := by
  dsimp only [t173629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194907_ok]
  decide +kernel
def t173628 : CertTree := (.dual 9998 [(833,p 0xb96940949c4a4c34618830c2),(3334,p 0x4a52)] [])
theorem t173628_ok : checkTreeNode 12 85 13 [1,4,0,6,7,3,12,8,0,9,2] [] [] t173628 = true := by
  decide +kernel
def t173627 : CertTree := (.conflictDup 1 3 3 6)
theorem t173627_ok : checkTreeNode 12 85 13 [1,4,12,6,7,3,0,8,0,9,2] [] [] t173627 = true := by
  decide +kernel
def t173626 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173626_ok : checkTreeNode 12 85 13 [1,4,0,6,7,3,0,8,0,9,2] [12] [] t173626 = true := by
  decide +kernel
def t139538 : CertTree := (.branch false t173680 [(2,t173681),(4,t173682)])
theorem t139538_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,11,10,8,7,2] [] [] t139538 = true := by
  dsimp only [t139538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173680_ok,t173681_ok,t173682_ok]
  decide +kernel
def t139537 : CertTree := (.conflictDup 3 5 8 11)
theorem t139537_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,0,10,8,7,2] [] [] t139537 = true := by
  decide +kernel
def t139536 : CertTree := (.conflictDup 2 4 8 11)
theorem t139536_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,0,10,8,7,2] [] [] t139536 = true := by
  decide +kernel
def t139535 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139535_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,0,10,8,7,2] [11] [] t139535 = true := by
  decide +kernel
def t139534 : CertTree := (.branch false t173677 [(2,t173678),(4,t173679)])
theorem t139534_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,10,11,8,7,2] [] [] t139534 = true := by
  dsimp only [t139534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173677_ok,t173678_ok,t173679_ok]
  decide +kernel
def t139533 : CertTree := (.conflictDup 3 5 8 11)
theorem t139533_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,10,0,8,7,2] [] [] t139533 = true := by
  decide +kernel
def t139532 : CertTree := (.conflictDup 2 4 8 11)
theorem t139532_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,10,0,8,7,2] [] [] t139532 = true := by
  decide +kernel
def t139531 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139531_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,10,0,8,7,2] [11] [] t139531 = true := by
  decide +kernel
def t139530 : CertTree := (.conflictDup 3 6 7 9)
theorem t139530_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,0,11,8,7,2] [] [] t139530 = true := by
  decide +kernel
def t139529 : CertTree := (.branch false t173674 [(2,t173675),(7,t173676)])
theorem t139529_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,11,0,8,7,2] [] [] t139529 = true := by
  dsimp only [t139529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173674_ok,t173675_ok,t173676_ok]
  decide +kernel
def t139528 : CertTree := (.conflictDup 2 4 8 11)
theorem t139528_ok : checkTreeNode 12 85 12 [1,4,11,6,10,3,0,0,8,7,2] [] [] t139528 = true := by
  decide +kernel
def t139527 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t139527_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,0,0,8,7,2] [11] [] t139527 = true := by
  decide +kernel
def t139526 : CertTree := (.conflictDup 6 8 8 11)
theorem t139526_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,11,8,10,7,2] [] [] t139526 = true := by
  decide +kernel
def t139525 : CertTree := (.conflictDup 3 5 8 10)
theorem t139525_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,0,8,10,7,2] [] [] t139525 = true := by
  decide +kernel
def t139524 : CertTree := (.conflictDup 2 4 8 10)
theorem t139524_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,0,8,10,7,2] [] [] t139524 = true := by
  decide +kernel
def t139523 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139523_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,0,8,10,7,2] [11] [] t139523 = true := by
  decide +kernel
def t139522 : CertTree := (.conflictDup 6 8 8 10)
theorem t139522_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,10,8,11,7,2] [] [] t139522 = true := by
  decide +kernel
def t139521 : CertTree := (.branch false t173671 [(2,t173672),(8,t173673)])
theorem t139521_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,10,8,0,7,2] [] [] t139521 = true := by
  dsimp only [t139521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173671_ok,t173672_ok,t173673_ok]
  decide +kernel
def t139520 : CertTree := (.conflictDup 1 4 5 8)
theorem t139520_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,10,8,0,7,2] [] [] t139520 = true := by
  decide +kernel
def t139519 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139519_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,10,8,0,7,2] [11] [] t139519 = true := by
  decide +kernel
def t139518 : CertTree := (.conflictDup 3 6 7 9)
theorem t139518_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,0,8,11,7,2] [] [] t139518 = true := by
  decide +kernel
def t139517 : CertTree := (.conflictDup 3 6 6 8)
theorem t139517_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,11,8,0,7,2] [] [] t139517 = true := by
  decide +kernel
def t139516 : CertTree := (.conflictDup 0 3 3 5)
theorem t139516_ok : checkTreeNode 12 85 12 [1,4,11,6,10,3,0,8,0,7,2] [] [] t139516 = true := by
  decide +kernel
def t139515 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139515_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,0,8,0,7,2] [11] [] t139515 = true := by
  decide +kernel
def t139514 : CertTree := (.branch false t173667 [(2,t173668),(4,t173669),(7,t173670)])
theorem t139514_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,8,0,10,7,2] [] [] t139514 = true := by
  dsimp only [t139514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173667_ok,t173668_ok,t173669_ok,t173670_ok]
  decide +kernel
def t139513 : CertTree := (.branch false t173663 [(2,t173664),(4,t173665),(8,t173666)])
theorem t139513_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,8,10,0,7,2] [] [] t139513 = true := by
  dsimp only [t139513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173663_ok,t173664_ok,t173665_ok,t173666_ok]
  decide +kernel
def t139512 : CertTree := (.branch false t173659 [(2,t173660),(7,t173661),(8,t173662)])
theorem t139512_ok : checkTreeNode 12 85 12 [1,4,0,6,10,3,8,0,0,7,2] [] [] t139512 = true := by
  dsimp only [t139512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173659_ok,t173660_ok,t173661_ok,t173662_ok]
  decide +kernel
def t139511 : CertTree := (.branch false t173655 [(2,t173656),(6,t173657),(8,t173658)])
theorem t139511_ok : checkTreeNode 12 85 12 [1,4,0,6,8,3,0,10,0,7,2] [] [] t139511 = true := by
  dsimp only [t139511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173655_ok,t173656_ok,t173657_ok,t173658_ok]
  decide +kernel
def t139510 : CertTree := (.branch false t173651 [(2,t173652),(7,t173653),(8,t173654)])
theorem t139510_ok : checkTreeNode 12 85 12 [1,4,0,6,8,3,10,0,0,7,2] [] [] t139510 = true := by
  dsimp only [t139510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173651_ok,t173652_ok,t173653_ok,t173654_ok]
  decide +kernel
def t139509 : CertTree := (.branch false t173648 [(2,t173649),(4,t173650)])
theorem t139509_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,11,9,7,8,2] [] [] t139509 = true := by
  dsimp only [t139509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173648_ok,t173649_ok,t173650_ok]
  decide +kernel
def t139508 : CertTree := (.conflictDup 3 5 8 11)
theorem t139508_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,0,9,7,8,2] [] [] t139508 = true := by
  decide +kernel
def t139507 : CertTree := (.conflictDup 2 4 8 11)
theorem t139507_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,0,9,7,8,2] [] [] t139507 = true := by
  decide +kernel
def t139506 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139506_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,0,9,7,8,2] [11] [] t139506 = true := by
  decide +kernel
def t139505 : CertTree := (.advance 5 7 t173647)
theorem t139505_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,9,11,7,8,2] [] [] t139505 = true := by
  dsimp only [t139505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173647_ok]
  decide +kernel
def t139504 : CertTree := (.conflictDup 3 5 8 11)
theorem t139504_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,9,0,7,8,2] [] [] t139504 = true := by
  decide +kernel
def t139503 : CertTree := (.conflictDup 2 4 8 11)
theorem t139503_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,9,0,7,8,2] [] [] t139503 = true := by
  decide +kernel
def t139502 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139502_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,9,0,7,8,2] [11] [] t139502 = true := by
  decide +kernel
def t139501 : CertTree := (.branch false t173644 [(2,t173645),(4,t173646)])
theorem t139501_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,11,7,9,8,2] [] [] t139501 = true := by
  dsimp only [t139501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173644_ok,t173645_ok,t173646_ok]
  decide +kernel
def t139500 : CertTree := (.conflictDup 3 5 8 10)
theorem t139500_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,0,7,9,8,2] [] [] t139500 = true := by
  decide +kernel
def t139499 : CertTree := (.conflictDup 2 4 8 10)
theorem t139499_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,0,7,9,8,2] [] [] t139499 = true := by
  decide +kernel
def t139498 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139498_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,0,7,9,8,2] [11] [] t139498 = true := by
  decide +kernel
def t139497 : CertTree := (.conflictDup 5 8 8 10)
theorem t139497_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,9,7,11,8,2] [] [] t139497 = true := by
  decide +kernel
def t139496 : CertTree := (.advance 5 7 t173643)
theorem t139496_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,9,7,0,8,2] [] [] t139496 = true := by
  dsimp only [t139496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173643_ok]
  decide +kernel
def t139495 : CertTree := (.conflictDup 0 3 6 8)
theorem t139495_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,9,7,0,8,2] [] [] t139495 = true := by
  decide +kernel
def t139494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139494_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,9,7,0,8,2] [11] [] t139494 = true := by
  decide +kernel
def t139493 : CertTree := (.conflictDup 3 6 7 9)
theorem t139493_ok : checkTreeNode 12 85 12 [1,4,0,6,9,3,0,7,11,8,2] [] [] t139493 = true := by
  decide +kernel
def t139492 : CertTree := (.conflictDup 3 6 6 8)
theorem t139492_ok : checkTreeNode 12 85 12 [1,4,0,6,9,3,11,7,0,8,2] [] [] t139492 = true := by
  decide +kernel
def t139491 : CertTree := (.conflictDup 1 3 3 5)
theorem t139491_ok : checkTreeNode 12 85 12 [1,4,11,6,9,3,0,7,0,8,2] [] [] t139491 = true := by
  decide +kernel
def t139490 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139490_ok : checkTreeNode 12 85 12 [1,4,0,6,9,3,0,7,0,8,2] [11] [] t139490 = true := by
  decide +kernel
def t139489 : CertTree := (.advance 9 11 t173642)
theorem t139489_ok : checkTreeNode 12 85 12 [1,4,0,6,8,3,0,7,9,10,2] [] [] t139489 = true := by
  dsimp only [t139489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173642_ok]
  decide +kernel
def t139488 : CertTree := (.branch false t173638 [(2,t173639),(4,t173640),(7,t173641)])
theorem t139488_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,7,0,8,9,2] [] [] t139488 = true := by
  dsimp only [t139488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173638_ok,t173639_ok,t173640_ok,t173641_ok]
  decide +kernel
def t139487 : CertTree := (.branch false t173634 [(2,t173635),(4,t173636),(8,t173637)])
theorem t139487_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,7,8,0,9,2] [] [] t139487 = true := by
  dsimp only [t139487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173634_ok,t173635_ok,t173636_ok,t173637_ok]
  decide +kernel
def t139486 : CertTree := (.branch false t173630 [(2,t173631),(6,t173632),(7,t173633)])
theorem t139486_ok : checkTreeNode 12 85 12 [1,4,0,6,7,3,0,0,8,9,2] [] [] t139486 = true := by
  dsimp only [t139486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173630_ok,t173631_ok,t173632_ok,t173633_ok]
  decide +kernel
def t139485 : CertTree := (.conflictDup 3 5 9 11)
theorem t139485_ok : checkTreeNode 12 85 12 [1,4,0,6,7,3,0,9,8,11,2] [] [] t139485 = true := by
  decide +kernel
def t139484 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t139484_ok : checkTreeNode 12 85 12 [1,4,0,6,7,3,11,9,8,0,2] [] [] t139484 = true := by
  decide +kernel
def t139483 : CertTree := (.conflictDup 2 4 7 9)
theorem t139483_ok : checkTreeNode 12 85 12 [1,4,11,6,7,3,0,9,8,0,2] [] [] t139483 = true := by
  decide +kernel
def t139482 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t139482_ok : checkTreeNode 12 85 12 [1,4,0,6,7,3,0,9,8,0,2] [11] [] t139482 = true := by
  decide +kernel
def t139481 : CertTree := (.branch false t173626 [(2,t173627),(6,t173628),(8,t173629)])
theorem t139481_ok : checkTreeNode 12 85 12 [1,4,0,6,7,3,0,8,0,9,2] [] [] t139481 = true := by
  dsimp only [t139481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173626_ok,t173627_ok,t173628_ok,t173629_ok]
  decide +kernel
def t100797 : CertTree := (.branch false t139535 [(2,t139536),(4,t139537),(6,t139538)])
theorem t100797_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,10,8,7,2] [] [] t100797 = true := by
  dsimp only [t100797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139535_ok,t139536_ok,t139537_ok,t139538_ok]
  decide +kernel
def t100796 : CertTree := (.branch false t139531 [(2,t139532),(4,t139533),(7,t139534)])
theorem t100796_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,10,0,8,7,2] [] [] t100796 = true := by
  dsimp only [t100796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139531_ok,t139532_ok,t139533_ok,t139534_ok]
  decide +kernel
def t100795 : CertTree := (.branch false t139527 [(2,t139528),(6,t139529),(7,t139530)])
theorem t100795_ok : checkTreeNode 12 85 11 [1,4,0,6,10,3,0,0,8,7,2] [] [] t100795 = true := by
  dsimp only [t100795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139527_ok,t139528_ok,t139529_ok,t139530_ok]
  decide +kernel
def t100794 : CertTree := (.conflictDup 0 3 8 10)
theorem t100794_ok : checkTreeNode 12 85 11 [1,4,10,6,0,3,0,0,8,7,2] [] [] t100794 = true := by
  decide +kernel
def t100793 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t100793_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,0,8,7,2] [10] [] t100793 = true := by
  decide +kernel
def t100792 : CertTree := (.branch false t139523 [(2,t139524),(4,t139525),(6,t139526)])
theorem t100792_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,8,10,7,2] [] [] t100792 = true := by
  dsimp only [t100792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139523_ok,t139524_ok,t139525_ok,t139526_ok]
  decide +kernel
def t100791 : CertTree := (.branch false t139519 [(2,t139520),(4,t139521),(8,t139522)])
theorem t100791_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,10,8,0,7,2] [] [] t100791 = true := by
  dsimp only [t100791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139519_ok,t139520_ok,t139521_ok,t139522_ok]
  decide +kernel
def t100790 : CertTree := (.branch false t139515 [(2,t139516),(6,t139517),(8,t139518)])
theorem t100790_ok : checkTreeNode 12 85 11 [1,4,0,6,10,3,0,8,0,7,2] [] [] t100790 = true := by
  dsimp only [t100790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139515_ok,t139516_ok,t139517_ok,t139518_ok]
  decide +kernel
def t100789 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t100789_ok : checkTreeNode 12 85 11 [1,4,10,6,0,3,0,8,0,7,2] [] [] t100789 = true := by
  decide +kernel
def t100788 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100788_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,8,0,7,2] [10] [] t100788 = true := by
  decide +kernel
def t100787 : CertTree := (.advance 5 7 t139514)
theorem t100787_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,8,0,10,7,2] [] [] t100787 = true := by
  dsimp only [t100787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139514_ok]
  decide +kernel
def t100786 : CertTree := (.advance 5 7 t139513)
theorem t100786_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,8,10,0,7,2] [] [] t100786 = true := by
  dsimp only [t100786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139513_ok]
  decide +kernel
def t100785 : CertTree := (.advance 5 7 t139512)
theorem t100785_ok : checkTreeNode 12 85 11 [1,4,0,6,10,3,8,0,0,7,2] [] [] t100785 = true := by
  dsimp only [t100785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139512_ok]
  decide +kernel
def t100784 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t100784_ok : checkTreeNode 12 85 11 [1,4,10,6,0,3,8,0,0,7,2] [] [] t100784 = true := by
  decide +kernel
def t100783 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t100783_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,8,0,0,7,2] [10] [] t100783 = true := by
  decide +kernel
def t100782 : CertTree := (.conflictDup 3 6 8 10)
theorem t100782_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,0,10,7,2] [] [] t100782 = true := by
  decide +kernel
def t100781 : CertTree := (.advance 4 6 t139511)
theorem t100781_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,10,0,7,2] [] [] t100781 = true := by
  dsimp only [t100781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139511_ok]
  decide +kernel
def t100780 : CertTree := (.advance 4 6 t139510)
theorem t100780_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,10,0,0,7,2] [] [] t100780 = true := by
  dsimp only [t100780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139510_ok]
  decide +kernel
def t100779 : CertTree := (.conflictDup 1 3 3 5)
theorem t100779_ok : checkTreeNode 12 85 11 [1,4,10,6,8,3,0,0,0,7,2] [] [] t100779 = true := by
  decide +kernel
def t100778 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t100778_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,0,0,7,2] [10] [] t100778 = true := by
  decide +kernel
def t100777 : CertTree := (.branch false t139506 [(2,t139507),(4,t139508),(6,t139509)])
theorem t100777_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,9,7,8,2] [] [] t100777 = true := by
  dsimp only [t100777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139506_ok,t139507_ok,t139508_ok,t139509_ok]
  decide +kernel
def t100776 : CertTree := (.branch false t139502 [(2,t139503),(4,t139504),(7,t139505)])
theorem t100776_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,9,0,7,8,2] [] [] t100776 = true := by
  dsimp only [t100776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139502_ok,t139503_ok,t139504_ok,t139505_ok]
  decide +kernel
def t100775 : CertTree := (.conflictDup 6 8 8 11)
theorem t100775_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,10,8,7,9,2] [] [] t100775 = true := by
  decide +kernel
def t100774 : CertTree := (.conflictDup 3 5 8 10)
theorem t100774_ok : checkTreeNode 12 85 11 [1,4,0,6,10,3,0,8,7,9,2] [] [] t100774 = true := by
  decide +kernel
def t100773 : CertTree := (.conflictDup 2 4 8 10)
theorem t100773_ok : checkTreeNode 12 85 11 [1,4,10,6,0,3,0,8,7,9,2] [] [] t100773 = true := by
  decide +kernel
def t100772 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100772_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,8,7,9,2] [10] [] t100772 = true := by
  decide +kernel
def t100771 : CertTree := (.conflictDup 4 6 9 11)
theorem t100771_ok : checkTreeNode 12 85 11 [1,4,0,6,9,3,8,0,7,10,2] [] [] t100771 = true := by
  decide +kernel
def t100770 : CertTree := (.conflictDup 3 6 6 8)
theorem t100770_ok : checkTreeNode 12 85 11 [1,4,0,6,9,3,8,10,7,0,2] [] [] t100770 = true := by
  decide +kernel
def t100769 : CertTree := (.conflictDup 1 4 4 7)
theorem t100769_ok : checkTreeNode 12 85 11 [1,4,10,6,9,3,8,0,7,0,2] [] [] t100769 = true := by
  decide +kernel
def t100768 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100768_ok : checkTreeNode 12 85 11 [1,4,0,6,9,3,8,0,7,0,2] [10] [] t100768 = true := by
  decide +kernel
def t100767 : CertTree := (.conflictDup 3 6 8 10)
theorem t100767_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,9,7,10,2] [] [] t100767 = true := by
  decide +kernel
def t100766 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t100766_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,10,9,7,0,2] [] [] t100766 = true := by
  decide +kernel
def t100765 : CertTree := (.conflictDup 2 4 7 9)
theorem t100765_ok : checkTreeNode 12 85 11 [1,4,10,6,8,3,0,9,7,0,2] [] [] t100765 = true := by
  decide +kernel
def t100764 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100764_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,9,7,0,2] [10] [] t100764 = true := by
  decide +kernel
def t100763 : CertTree := (.conflictDup 5 7 9 11)
theorem t100763_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,9,0,7,10,2] [] [] t100763 = true := by
  decide +kernel
def t100762 : CertTree := (.conflictDup 3 6 7 9)
theorem t100762_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,9,10,7,0,2] [] [] t100762 = true := by
  decide +kernel
def t100761 : CertTree := (.conflictDup 1 4 4 7)
theorem t100761_ok : checkTreeNode 12 85 11 [1,4,10,6,8,3,9,0,7,0,2] [] [] t100761 = true := by
  decide +kernel
def t100760 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100760_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,9,0,7,0,2] [10] [] t100760 = true := by
  decide +kernel
def t100759 : CertTree := (.branch false t139498 [(2,t139499),(4,t139500),(6,t139501)])
theorem t100759_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,7,9,8,2] [] [] t100759 = true := by
  dsimp only [t100759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139498_ok,t139499_ok,t139500_ok,t139501_ok]
  decide +kernel
def t100758 : CertTree := (.branch false t139494 [(2,t139495),(4,t139496),(8,t139497)])
theorem t100758_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,9,7,0,8,2] [] [] t100758 = true := by
  dsimp only [t100758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139494_ok,t139495_ok,t139496_ok,t139497_ok]
  decide +kernel
def t100757 : CertTree := (.branch false t139490 [(2,t139491),(6,t139492),(8,t139493)])
theorem t100757_ok : checkTreeNode 12 85 11 [1,4,0,6,9,3,0,7,0,8,2] [] [] t100757 = true := by
  dsimp only [t100757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139490_ok,t139491_ok,t139492_ok,t139493_ok]
  decide +kernel
def t100756 : CertTree := (.conflictDup 6 8 8 10)
theorem t100756_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,10,7,8,9,2] [] [] t100756 = true := by
  decide +kernel
def t100755 : CertTree := (.conflictDup 3 6 8 11)
theorem t100755_ok : checkTreeNode 12 85 11 [1,4,0,6,10,3,0,7,8,9,2] [] [] t100755 = true := by
  decide +kernel
def t100754 : CertTree := (.conflictDup 0 3 7 9)
theorem t100754_ok : checkTreeNode 12 85 11 [1,4,10,6,0,3,0,7,8,9,2] [] [] t100754 = true := by
  decide +kernel
def t100753 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100753_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,7,8,9,2] [10] [] t100753 = true := by
  decide +kernel
def t100752 : CertTree := (.advance 4 6 t139489)
theorem t100752_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,7,9,10,2] [] [] t100752 = true := by
  dsimp only [t100752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139489_ok]
  decide +kernel
def t100751 : CertTree := (.conflictDup 3 6 6 8)
theorem t100751_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,10,7,9,0,2] [] [] t100751 = true := by
  decide +kernel
def t100750 : CertTree := (.conflictDup 2 4 7 9)
theorem t100750_ok : checkTreeNode 12 85 11 [1,4,10,6,8,3,0,7,9,0,2] [] [] t100750 = true := by
  decide +kernel
def t100749 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100749_ok : checkTreeNode 12 85 11 [1,4,0,6,8,3,0,7,9,0,2] [10] [] t100749 = true := by
  decide +kernel
def t100748 : CertTree := (.advance 9 11 t139488)
theorem t100748_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,7,0,8,9,2] [] [] t100748 = true := by
  dsimp only [t100748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139488_ok]
  decide +kernel
def t100747 : CertTree := (.advance 9 11 t139487)
theorem t100747_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,7,8,0,9,2] [] [] t100747 = true := by
  dsimp only [t100747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139487_ok]
  decide +kernel
def t100746 : CertTree := (.advance 9 11 t139486)
theorem t100746_ok : checkTreeNode 12 85 11 [1,4,0,6,7,3,0,0,8,9,2] [] [] t100746 = true := by
  dsimp only [t100746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139486_ok]
  decide +kernel
def t100745 : CertTree := (.branch false t139482 [(2,t139483),(6,t139484),(9,t139485)])
theorem t100745_ok : checkTreeNode 12 85 11 [1,4,0,6,7,3,0,9,8,0,2] [] [] t100745 = true := by
  dsimp only [t100745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139482_ok,t139483_ok,t139484_ok,t139485_ok]
  decide +kernel
def t100744 : CertTree := (.advance 9 11 t139481)
theorem t100744_ok : checkTreeNode 12 85 11 [1,4,0,6,7,3,0,8,0,9,2] [] [] t100744 = true := by
  dsimp only [t100744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139481_ok]
  decide +kernel
def t62902 : CertTree := (.branch false t100793 [(2,t100794),(4,t100795),(6,t100796),(7,t100797)])
theorem t62902_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,0,8,7,2] [] [] t62902 = true := by
  dsimp only [t62902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100793_ok,t100794_ok,t100795_ok,t100796_ok,t100797_ok]
  decide +kernel
def t62901 : CertTree := (.branch false t100788 [(2,t100789),(4,t100790),(6,t100791),(8,t100792)])
theorem t62901_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,8,0,7,2] [] [] t62901 = true := by
  dsimp only [t62901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100788_ok,t100789_ok,t100790_ok,t100791_ok,t100792_ok]
  decide +kernel
def t62900 : CertTree := (.branch false t100783 [(2,t100784),(4,t100785),(7,t100786),(8,t100787)])
theorem t62900_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,0,0,7,2] [] [] t62900 = true := by
  dsimp only [t62900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100783_ok,t100784_ok,t100785_ok,t100786_ok,t100787_ok]
  decide +kernel
def t62899 : CertTree := (.branch false t100778 [(2,t100779),(6,t100780),(7,t100781),(8,t100782)])
theorem t62899_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,0,0,7,2] [] [] t62899 = true := by
  dsimp only [t62899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100778_ok,t100779_ok,t100780_ok,t100781_ok,t100782_ok]
  decide +kernel
def t62898 : CertTree := (.advance 9 11 t100777)
theorem t62898_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,9,7,8,2] [] [] t62898 = true := by
  dsimp only [t62898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100777_ok]
  decide +kernel
def t62897 : CertTree := (.advance 9 11 t100776)
theorem t62897_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,9,0,7,8,2] [] [] t62897 = true := by
  dsimp only [t62897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100776_ok]
  decide +kernel
def t62896 : CertTree := (.conflictDup 3 5 8 10)
theorem t62896_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,0,0,7,8,2] [] [] t62896 = true := by
  decide +kernel
def t62895 : CertTree := (.conflictDup 2 4 8 10)
theorem t62895_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,0,0,7,8,2] [] [] t62895 = true := by
  decide +kernel
def t62894 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t62894_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,0,7,8,2] [9] [] t62894 = true := by
  decide +kernel
def t62893 : CertTree := (.branch false t100772 [(2,t100773),(4,t100774),(6,t100775)])
theorem t62893_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,8,7,9,2] [] [] t62893 = true := by
  dsimp only [t62893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100772_ok,t100773_ok,t100774_ok,t100775_ok]
  decide +kernel
def t62892 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t62892_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,9,8,7,0,2] [] [] t62892 = true := by
  decide +kernel
def t62891 : CertTree := (.conflictDup 3 5 7 9)
theorem t62891_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,0,8,7,0,2] [] [] t62891 = true := by
  decide +kernel
def t62890 : CertTree := (.conflictDup 2 4 7 9)
theorem t62890_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,0,8,7,0,2] [] [] t62890 = true := by
  decide +kernel
def t62889 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t62889_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,8,7,0,2] [9] [] t62889 = true := by
  decide +kernel
def t62888 : CertTree := (.conflictDup 5 7 9 11)
theorem t62888_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,0,7,9,2] [] [] t62888 = true := by
  decide +kernel
def t62887 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t62887_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,9,7,0,2] [] [] t62887 = true := by
  decide +kernel
def t62886 : CertTree := (.branch false t100768 [(2,t100769),(7,t100770),(9,t100771)])
theorem t62886_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,8,0,7,0,2] [] [] t62886 = true := by
  dsimp only [t62886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100768_ok,t100769_ok,t100770_ok,t100771_ok]
  decide +kernel
def t62885 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t62885_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,8,0,7,0,2] [] [] t62885 = true := by
  decide +kernel
def t62884 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t62884_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,0,7,0,2] [9] [] t62884 = true := by
  decide +kernel
def t62883 : CertTree := (.conflictDup 4 6 9 11)
theorem t62883_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,0,7,9,2] [] [] t62883 = true := by
  decide +kernel
def t62882 : CertTree := (.branch false t100764 [(2,t100765),(6,t100766),(9,t100767)])
theorem t62882_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,9,7,0,2] [] [] t62882 = true := by
  dsimp only [t62882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100764_ok,t100765_ok,t100766_ok,t100767_ok]
  decide +kernel
def t62881 : CertTree := (.branch false t100760 [(2,t100761),(7,t100762),(9,t100763)])
theorem t62881_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,9,0,7,0,2] [] [] t62881 = true := by
  dsimp only [t62881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100760_ok,t100761_ok,t100762_ok,t100763_ok]
  decide +kernel
def t62880 : CertTree := (.conflictDup 0 3 3 5)
theorem t62880_ok : checkTreeNode 12 85 10 [1,4,9,6,8,3,0,0,7,0,2] [] [] t62880 = true := by
  decide +kernel
def t62879 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t62879_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,0,7,0,2] [9] [] t62879 = true := by
  decide +kernel
def t62878 : CertTree := (.advance 9 11 t100759)
theorem t62878_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,7,9,8,2] [] [] t62878 = true := by
  dsimp only [t62878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100759_ok]
  decide +kernel
def t62877 : CertTree := (.advance 9 11 t100758)
theorem t62877_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,9,7,0,8,2] [] [] t62877 = true := by
  dsimp only [t62877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100758_ok]
  decide +kernel
def t62876 : CertTree := (.advance 9 11 t100757)
theorem t62876_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,0,7,0,8,2] [] [] t62876 = true := by
  dsimp only [t62876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100757_ok]
  decide +kernel
def t62875 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t62875_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,0,7,0,8,2] [] [] t62875 = true := by
  decide +kernel
def t62874 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t62874_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,7,0,8,2] [9] [] t62874 = true := by
  decide +kernel
def t62873 : CertTree := (.branch false t100753 [(2,t100754),(4,t100755),(6,t100756)])
theorem t62873_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,7,8,9,2] [] [] t62873 = true := by
  dsimp only [t62873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100753_ok,t100754_ok,t100755_ok,t100756_ok]
  decide +kernel
def t62872 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t62872_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,9,7,8,0,2] [] [] t62872 = true := by
  decide +kernel
def t62871 : CertTree := (.conflictDup 3 5 7 9)
theorem t62871_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,0,7,8,0,2] [] [] t62871 = true := by
  decide +kernel
def t62870 : CertTree := (.conflictDup 2 4 7 9)
theorem t62870_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,0,7,8,0,2] [] [] t62870 = true := by
  decide +kernel
def t62869 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t62869_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,7,8,0,2] [9] [] t62869 = true := by
  decide +kernel
def t62868 : CertTree := (.conflictDup 5 7 9 11)
theorem t62868_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,7,0,9,2] [] [] t62868 = true := by
  decide +kernel
def t62867 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t62867_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,7,9,0,2] [] [] t62867 = true := by
  decide +kernel
def t62866 : CertTree := (.conflictDup 3 5 6 8)
theorem t62866_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,8,7,0,0,2] [] [] t62866 = true := by
  decide +kernel
def t62865 : CertTree := (.conflictDup 2 4 6 8)
theorem t62865_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,8,7,0,0,2] [] [] t62865 = true := by
  decide +kernel
def t62864 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t62864_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,7,0,0,2] [9] [] t62864 = true := by
  decide +kernel
def t62863 : CertTree := (.conflictDup 4 6 9 11)
theorem t62863_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,7,0,9,2] [] [] t62863 = true := by
  decide +kernel
def t62862 : CertTree := (.branch false t100749 [(2,t100750),(6,t100751),(9,t100752)])
theorem t62862_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,7,9,0,2] [] [] t62862 = true := by
  dsimp only [t62862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100749_ok,t100750_ok,t100751_ok,t100752_ok]
  decide +kernel
def t62861 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t62861_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,9,7,0,0,2] [] [] t62861 = true := by
  decide +kernel
def t62860 : CertTree := (.conflictDup 0 3 3 5)
theorem t62860_ok : checkTreeNode 12 85 10 [1,4,9,6,8,3,0,7,0,0,2] [] [] t62860 = true := by
  decide +kernel
def t62859 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t62859_ok : checkTreeNode 12 85 10 [1,4,0,6,8,3,0,7,0,0,2] [9] [] t62859 = true := by
  decide +kernel
def t62858 : CertTree := (.advance 5 7 t100748)
theorem t62858_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,7,0,8,9,2] [] [] t62858 = true := by
  dsimp only [t62858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100748_ok]
  decide +kernel
def t62857 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t62857_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,7,9,8,0,2] [] [] t62857 = true := by
  decide +kernel
def t62856 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t62856_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,7,0,8,0,2] [] [] t62856 = true := by
  decide +kernel
def t62855 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t62855_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,7,0,8,0,2] [] [] t62855 = true := by
  decide +kernel
def t62854 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t62854_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,7,0,8,0,2] [9] [] t62854 = true := by
  decide +kernel
def t62853 : CertTree := (.advance 5 7 t100747)
theorem t62853_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,7,8,0,9,2] [] [] t62853 = true := by
  dsimp only [t62853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100747_ok]
  decide +kernel
def t62852 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t62852_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,7,8,9,0,2] [] [] t62852 = true := by
  decide +kernel
def t62851 : CertTree := (.conflictDup 3 5 6 8)
theorem t62851_ok : checkTreeNode 12 85 10 [1,4,0,6,9,3,7,8,0,0,2] [] [] t62851 = true := by
  decide +kernel
def t62850 : CertTree := (.conflictDup 2 4 6 8)
theorem t62850_ok : checkTreeNode 12 85 10 [1,4,9,6,0,3,7,8,0,0,2] [] [] t62850 = true := by
  decide +kernel
def t62849 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t62849_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,7,8,0,0,2] [9] [] t62849 = true := by
  decide +kernel
def t62848 : CertTree := (.advance 4 6 t100746)
theorem t62848_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,0,0,8,9,2] [] [] t62848 = true := by
  dsimp only [t62848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100746_ok]
  decide +kernel
def t62847 : CertTree := (.advance 4 6 t100745)
theorem t62847_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,0,9,8,0,2] [] [] t62847 = true := by
  dsimp only [t62847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100745_ok]
  decide +kernel
def t62846 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t62846_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,9,0,8,0,2] [] [] t62846 = true := by
  decide +kernel
def t62845 : CertTree := (.conflictDup 1 3 3 5)
theorem t62845_ok : checkTreeNode 12 85 10 [1,4,9,6,7,3,0,0,8,0,2] [] [] t62845 = true := by
  decide +kernel
def t62844 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t62844_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,0,0,8,0,2] [9] [] t62844 = true := by
  decide +kernel
def t62843 : CertTree := (.advance 4 6 t100744)
theorem t62843_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,0,8,0,9,2] [] [] t62843 = true := by
  dsimp only [t62843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100744_ok]
  decide +kernel
def t62842 : CertTree := (.dual 9998 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2),(3750,p 0x5294)] [])
theorem t62842_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,0,8,9,0,2] [] [] t62842 = true := by
  decide +kernel
def t62841 : CertTree := (.dual 10001 [(667,p 0x2eb96940b49c4a4c34518828c2),(333,p 0x175cb4a04a4e34518828c2),(1000,p 0x2a4a52)] [])
theorem t62841_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,9,8,0,0,2] [] [] t62841 = true := by
  decide +kernel
def t62840 : CertTree := (.conflictDup 1 3 3 5)
theorem t62840_ok : checkTreeNode 12 85 10 [1,4,9,6,7,3,0,8,0,0,2] [] [] t62840 = true := by
  decide +kernel
def t62839 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t62839_ok : checkTreeNode 12 85 10 [1,4,0,6,7,3,0,8,0,0,2] [9] [] t62839 = true := by
  decide +kernel
def t33538 : CertTree := (.advance 9 11 t62902)
theorem t33538_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,0,8,7,2] [] [] t33538 = true := by
  dsimp only [t33538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62902_ok]
  decide +kernel
def t33537 : CertTree := (.advance 9 11 t62901)
theorem t33537_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,8,0,7,2] [] [] t33537 = true := by
  dsimp only [t33537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62901_ok]
  decide +kernel
def t33536 : CertTree := (.advance 9 11 t62900)
theorem t33536_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,8,0,0,7,2] [] [] t33536 = true := by
  dsimp only [t33536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62900_ok]
  decide +kernel
def t33535 : CertTree := (.advance 9 11 t62899)
theorem t33535_ok : checkTreeNode 12 85 9 [1,4,0,6,8,3,0,0,0,7,2] [] [] t33535 = true := by
  dsimp only [t33535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62899_ok]
  decide +kernel
def t33534 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t33534_ok : checkTreeNode 12 85 9 [1,4,8,6,0,3,0,0,0,7,2] [] [] t33534 = true := by
  decide +kernel
def t33533 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t33533_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,0,0,7,2] [8] [] t33533 = true := by
  decide +kernel
def t33532 : CertTree := (.branch false t62894 [(2,t62895),(4,t62896),(6,t62897),(7,t62898)])
theorem t33532_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,0,7,8,2] [] [] t33532 = true := by
  dsimp only [t33532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62894_ok,t62895_ok,t62896_ok,t62897_ok,t62898_ok]
  decide +kernel
def t33531 : CertTree := (.branch false t62889 [(2,t62890),(4,t62891),(6,t62892),(9,t62893)])
theorem t33531_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,8,7,0,2] [] [] t33531 = true := by
  dsimp only [t33531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62889_ok,t62890_ok,t62891_ok,t62892_ok,t62893_ok]
  decide +kernel
def t33530 : CertTree := (.branch false t62884 [(2,t62885),(4,t62886),(7,t62887),(9,t62888)])
theorem t33530_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,8,0,7,0,2] [] [] t33530 = true := by
  dsimp only [t33530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62884_ok,t62885_ok,t62886_ok,t62887_ok,t62888_ok]
  decide +kernel
def t33529 : CertTree := (.branch false t62879 [(2,t62880),(6,t62881),(7,t62882),(9,t62883)])
theorem t33529_ok : checkTreeNode 12 85 9 [1,4,0,6,8,3,0,0,7,0,2] [] [] t33529 = true := by
  dsimp only [t33529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62879_ok,t62880_ok,t62881_ok,t62882_ok,t62883_ok]
  decide +kernel
def t33528 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t33528_ok : checkTreeNode 12 85 9 [1,4,8,6,0,3,0,0,7,0,2] [] [] t33528 = true := by
  decide +kernel
def t33527 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t33527_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,0,7,0,2] [8] [] t33527 = true := by
  decide +kernel
def t33526 : CertTree := (.branch false t62874 [(2,t62875),(4,t62876),(6,t62877),(8,t62878)])
theorem t33526_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,7,0,8,2] [] [] t33526 = true := by
  dsimp only [t33526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62874_ok,t62875_ok,t62876_ok,t62877_ok,t62878_ok]
  decide +kernel
def t33525 : CertTree := (.branch false t62869 [(2,t62870),(4,t62871),(6,t62872),(9,t62873)])
theorem t33525_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,7,8,0,2] [] [] t33525 = true := by
  dsimp only [t33525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62869_ok,t62870_ok,t62871_ok,t62872_ok,t62873_ok]
  decide +kernel
def t33524 : CertTree := (.branch false t62864 [(2,t62865),(4,t62866),(8,t62867),(9,t62868)])
theorem t33524_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,8,7,0,0,2] [] [] t33524 = true := by
  dsimp only [t33524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62864_ok,t62865_ok,t62866_ok,t62867_ok,t62868_ok]
  decide +kernel
def t33523 : CertTree := (.branch false t62859 [(2,t62860),(6,t62861),(8,t62862),(9,t62863)])
theorem t33523_ok : checkTreeNode 12 85 9 [1,4,0,6,8,3,0,7,0,0,2] [] [] t33523 = true := by
  dsimp only [t33523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62859_ok,t62860_ok,t62861_ok,t62862_ok,t62863_ok]
  decide +kernel
def t33522 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t33522_ok : checkTreeNode 12 85 9 [1,4,8,6,0,3,0,7,0,0,2] [] [] t33522 = true := by
  decide +kernel
def t33521 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t33521_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,7,0,0,2] [8] [] t33521 = true := by
  decide +kernel
def t33520 : CertTree := (.conflictDup 5 7 9 11)
theorem t33520_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,7,0,0,8,2] [] [] t33520 = true := by
  decide +kernel
def t33519 : CertTree := (.branch false t62854 [(2,t62855),(4,t62856),(7,t62857),(9,t62858)])
theorem t33519_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,7,0,8,0,2] [] [] t33519 = true := by
  dsimp only [t33519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62854_ok,t62855_ok,t62856_ok,t62857_ok,t62858_ok]
  decide +kernel
def t33518 : CertTree := (.branch false t62849 [(2,t62850),(4,t62851),(8,t62852),(9,t62853)])
theorem t33518_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,7,8,0,0,2] [] [] t33518 = true := by
  dsimp only [t33518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62849_ok,t62850_ok,t62851_ok,t62852_ok,t62853_ok]
  decide +kernel
def t33517 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t33517_ok : checkTreeNode 12 85 9 [1,4,0,6,8,3,7,0,0,0,2] [] [] t33517 = true := by
  decide +kernel
def t33516 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t33516_ok : checkTreeNode 12 85 9 [1,4,8,6,0,3,7,0,0,0,2] [] [] t33516 = true := by
  decide +kernel
def t33515 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t33515_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,7,0,0,0,2] [8] [] t33515 = true := by
  decide +kernel
def t33514 : CertTree := (.conflictDup 4 6 9 11)
theorem t33514_ok : checkTreeNode 12 85 9 [1,4,0,6,7,3,0,0,0,8,2] [] [] t33514 = true := by
  decide +kernel
def t33513 : CertTree := (.branch false t62844 [(2,t62845),(6,t62846),(7,t62847),(9,t62848)])
theorem t33513_ok : checkTreeNode 12 85 9 [1,4,0,6,7,3,0,0,8,0,2] [] [] t33513 = true := by
  dsimp only [t33513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62844_ok,t62845_ok,t62846_ok,t62847_ok,t62848_ok]
  decide +kernel
def t33512 : CertTree := (.branch false t62839 [(2,t62840),(6,t62841),(8,t62842),(9,t62843)])
theorem t33512_ok : checkTreeNode 12 85 9 [1,4,0,6,7,3,0,8,0,0,2] [] [] t33512 = true := by
  dsimp only [t33512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62839_ok,t62840_ok,t62841_ok,t62842_ok,t62843_ok]
  decide +kernel
def t33511 : CertTree := (.dual 10004 [(499,p 0x175d72907128309414420834618830c2),(277,p 0xbaeb908388418420a34618830c2),(692,p 0x1754842018c6),(1385,p 0xba64210)] [])
theorem t33511_ok : checkTreeNode 12 85 9 [1,4,0,6,7,3,8,0,0,0,2] [] [] t33511 = true := by
  decide +kernel
def t33510 : CertTree := (.conflictDup 0 3 3 5)
theorem t33510_ok : checkTreeNode 12 85 9 [1,4,8,6,7,3,0,0,0,0,2] [] [] t33510 = true := by
  decide +kernel
def t33509 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t33509_ok : checkTreeNode 12 85 9 [1,4,0,6,7,3,0,0,0,0,2] [8] [] t33509 = true := by
  decide +kernel
def t16850 : CertTree := (.branch false t33533 [(2,t33534),(4,t33535),(6,t33536),(7,t33537),(8,t33538)])
theorem t16850_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,0,0,7,2] [] [] t16850 = true := by
  dsimp only [t16850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33533_ok,t33534_ok,t33535_ok,t33536_ok,t33537_ok,t33538_ok]
  decide +kernel
def t16849 : CertTree := (.branch false t33527 [(2,t33528),(4,t33529),(6,t33530),(7,t33531),(9,t33532)])
theorem t16849_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,0,7,0,2] [] [] t16849 = true := by
  dsimp only [t16849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33527_ok,t33528_ok,t33529_ok,t33530_ok,t33531_ok,t33532_ok]
  decide +kernel
def t16848 : CertTree := (.branch false t33521 [(2,t33522),(4,t33523),(6,t33524),(8,t33525),(9,t33526)])
theorem t16848_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,7,0,0,2] [] [] t16848 = true := by
  dsimp only [t16848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33521_ok,t33522_ok,t33523_ok,t33524_ok,t33525_ok,t33526_ok]
  decide +kernel
def t16847 : CertTree := (.branch false t33515 [(2,t33516),(4,t33517),(7,t33518),(8,t33519),(9,t33520)])
theorem t16847_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,7,0,0,0,2] [] [] t16847 = true := by
  dsimp only [t16847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33515_ok,t33516_ok,t33517_ok,t33518_ok,t33519_ok,t33520_ok]
  decide +kernel
def t16846 : CertTree := (.branch false t33509 [(2,t33510),(6,t33511),(7,t33512),(8,t33513),(9,t33514)])
theorem t16846_ok : checkTreeNode 12 85 8 [1,4,0,6,7,3,0,0,0,0,2] [] [] t16846 = true := by
  dsimp only [t16846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33509_ok,t33510_ok,t33511_ok,t33512_ok,t33513_ok,t33514_ok]
  decide +kernel
def t16845 : CertTree := (.dual 10001 [(1667,p 0xbae9a241cc3462902946),(833,p 0x175d3448398314a)] [])
theorem t16845_ok : checkTreeNode 12 85 8 [1,4,7,6,0,3,0,0,0,0,2] [] [] t16845 = true := by
  decide +kernel
def t16844 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t16844_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,0,0,0,2] [7] [] t16844 = true := by
  decide +kernel
def t7821 : CertTree := (.branch false t16844 [(2,t16845),(4,t16846),(6,t16847),(7,t16848),(8,t16849),(9,t16850)])
theorem t7821_ok : checkTreeNode 12 85 7 [1,4,0,6,0,3,0,0,0,0,2] [] [] t7821 = true := by
  dsimp only [t7821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16844_ok,t16845_ok,t16846_ok,t16847_ok,t16848_ok,t16849_ok,t16850_ok]
  decide +kernel
end Pure12L85
