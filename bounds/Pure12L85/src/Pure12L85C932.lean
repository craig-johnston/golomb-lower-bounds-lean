import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210347 : CertTree := (.conflictDup 5 7 8 10)
theorem t210347_ok : checkTreeNode 12 85 17 [1,3,10,11,8,12,6,9,16,2,5] [] [] t210347 = true := by
  decide +kernel
def t210346 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210346_ok : checkTreeNode 12 85 17 [1,3,10,11,8,12,6,9,0,2,5] [16] [] t210346 = true := by
  decide +kernel
def t210345 : CertTree := (.conflictDup 4 7 8 11)
theorem t210345_ok : checkTreeNode 12 85 17 [1,3,10,11,8,9,6,12,16,2,5] [] [] t210345 = true := by
  decide +kernel
def t210344 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210344_ok : checkTreeNode 12 85 17 [1,3,10,11,8,9,6,12,0,2,5] [16] [] t210344 = true := by
  decide +kernel
def t208729 : CertTree := (.branch false t210346 [(8,t210347)])
theorem t208729_ok : checkTreeNode 12 85 16 [1,3,10,11,8,12,6,9,0,2,5] [] [] t208729 = true := by
  dsimp only [t208729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210346_ok,t210347_ok]
  decide +kernel
def t208728 : CertTree := (.branch false t210344 [(8,t210345)])
theorem t208728_ok : checkTreeNode 12 85 16 [1,3,10,11,8,9,6,12,0,2,5] [] [] t208728 = true := by
  dsimp only [t208728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210344_ok,t210345_ok]
  decide +kernel
def t203201 : CertTree := (.advance 6 8 t208729)
theorem t203201_ok : checkTreeNode 12 85 15 [1,3,10,11,8,12,6,9,0,2,5] [] [] t203201 = true := by
  dsimp only [t203201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208729_ok]
  decide +kernel
def t203200 : CertTree := (.advance 5 7 t208728)
theorem t203200_ok : checkTreeNode 12 85 15 [1,3,10,11,8,9,6,12,0,2,5] [] [] t203200 = true := by
  dsimp only [t203200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208728_ok]
  decide +kernel
def t203199 : CertTree := (.conflictDup 6 8 8 10)
theorem t203199_ok : checkTreeNode 12 85 15 [1,3,9,11,8,0,6,10,14,2,5] [] [] t203199 = true := by
  decide +kernel
def t203198 : CertTree := (.conflictDup 2 4 5 7)
theorem t203198_ok : checkTreeNode 12 85 15 [1,3,9,11,8,14,6,10,0,2,5] [] [] t203198 = true := by
  decide +kernel
def t203197 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203197_ok : checkTreeNode 12 85 15 [1,3,9,11,8,0,6,10,0,2,5] [14] [] t203197 = true := by
  decide +kernel
def t203196 : CertTree := (.conflictDup 2 5 7 10)
theorem t203196_ok : checkTreeNode 12 85 15 [1,3,9,10,8,0,6,11,14,2,5] [] [] t203196 = true := by
  decide +kernel
def t203195 : CertTree := (.conflictDup 0 5 5 8)
theorem t203195_ok : checkTreeNode 12 85 15 [1,3,9,10,8,14,6,11,0,2,5] [] [] t203195 = true := by
  decide +kernel
def t203194 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203194_ok : checkTreeNode 12 85 15 [1,3,9,10,8,0,6,11,0,2,5] [14] [] t203194 = true := by
  decide +kernel
def t190427 : CertTree := (.conflictDup 4 7 7 10)
theorem t190427_ok : checkTreeNode 12 85 14 [1,3,0,12,10,8,6,13,9,2,5] [] [] t190427 = true := by
  decide +kernel
def t190426 : CertTree := (.conflictDup 1 3 8 11)
theorem t190426_ok : checkTreeNode 12 85 14 [1,3,13,12,10,8,6,0,9,2,5] [] [] t190426 = true := by
  decide +kernel
def t190425 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190425_ok : checkTreeNode 12 85 14 [1,3,0,12,10,8,6,0,9,2,5] [13] [] t190425 = true := by
  decide +kernel
def t190424 : CertTree := (.conflictDup 3 5 7 10)
theorem t190424_ok : checkTreeNode 12 85 14 [1,3,0,10,13,8,6,12,9,2,5] [] [] t190424 = true := by
  decide +kernel
def t190423 : CertTree := (.conflictDup 1 3 8 11)
theorem t190423_ok : checkTreeNode 12 85 14 [1,3,13,10,0,8,6,12,9,2,5] [] [] t190423 = true := by
  decide +kernel
def t190422 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190422_ok : checkTreeNode 12 85 14 [1,3,0,10,0,8,6,12,9,2,5] [13] [] t190422 = true := by
  decide +kernel
def t190421 : CertTree := (.conflictDup 3 5 7 9)
theorem t190421_ok : checkTreeNode 12 85 14 [1,3,0,10,12,8,6,13,9,2,5] [] [] t190421 = true := by
  decide +kernel
def t190420 : CertTree := (.conflictDup 1 3 8 11)
theorem t190420_ok : checkTreeNode 12 85 14 [1,3,13,10,12,8,6,0,9,2,5] [] [] t190420 = true := by
  decide +kernel
def t190419 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190419_ok : checkTreeNode 12 85 14 [1,3,0,10,12,8,6,0,9,2,5] [13] [] t190419 = true := by
  decide +kernel
def t190418 : CertTree := (.conflictDup 4 7 7 10)
theorem t190418_ok : checkTreeNode 12 85 14 [1,3,0,9,11,8,6,13,10,2,5] [] [] t190418 = true := by
  decide +kernel
def t190417 : CertTree := (.conflictDup 0 3 8 11)
theorem t190417_ok : checkTreeNode 12 85 14 [1,3,13,9,11,8,6,0,10,2,5] [] [] t190417 = true := by
  decide +kernel
def t190416 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190416_ok : checkTreeNode 12 85 14 [1,3,0,9,11,8,6,0,10,2,5] [13] [] t190416 = true := by
  decide +kernel
def t190415 : CertTree := (.advance 0 3 t203201)
theorem t190415_ok : checkTreeNode 12 85 14 [1,3,10,11,8,12,6,9,0,2,5] [] [] t190415 = true := by
  dsimp only [t190415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203201_ok]
  decide +kernel
def t190414 : CertTree := (.advance 0 3 t203200)
theorem t190414_ok : checkTreeNode 12 85 14 [1,3,10,11,8,9,6,12,0,2,5] [] [] t190414 = true := by
  dsimp only [t190414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203200_ok]
  decide +kernel
def t190413 : CertTree := (.branch false t203197 [(5,t203198),(8,t203199)])
theorem t190413_ok : checkTreeNode 12 85 14 [1,3,9,11,8,0,6,10,0,2,5] [] [] t190413 = true := by
  dsimp only [t190413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203197_ok,t203198_ok,t203199_ok]
  decide +kernel
def t190412 : CertTree := (.branch false t203194 [(5,t203195),(8,t203196)])
theorem t190412_ok : checkTreeNode 12 85 14 [1,3,9,10,8,0,6,11,0,2,5] [] [] t190412 = true := by
  dsimp only [t190412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203194_ok,t203195_ok,t203196_ok]
  decide +kernel
def t165034 : CertTree := (.conflictDup 4 6 8 11)
theorem t165034_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,6,8,12,2,5] [] [] t165034 = true := by
  decide +kernel
def t165033 : CertTree := (.conflictDup 2 4 5 8)
theorem t165033_ok : checkTreeNode 12 85 13 [1,3,12,11,10,9,6,8,0,2,5] [] [] t165033 = true := by
  decide +kernel
def t165032 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165032_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,6,8,0,2,5] [12] [] t165032 = true := by
  decide +kernel
def t165031 : CertTree := (.conflictDup 6 8 8 10)
theorem t165031_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,6,8,12,2,5] [] [] t165031 = true := by
  decide +kernel
def t165030 : CertTree := (.conflictDup 1 3 5 7)
theorem t165030_ok : checkTreeNode 12 85 13 [1,3,12,10,11,9,6,8,0,2,5] [] [] t165030 = true := by
  decide +kernel
def t165029 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165029_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,6,8,0,2,5] [12] [] t165029 = true := by
  decide +kernel
def t165028 : CertTree := (.conflictDup 4 6 8 11)
theorem t165028_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,6,8,12,2,5] [] [] t165028 = true := by
  decide +kernel
def t165027 : CertTree := (.conflictDup 0 3 5 7)
theorem t165027_ok : checkTreeNode 12 85 13 [1,3,12,11,9,10,6,8,0,2,5] [] [] t165027 = true := by
  decide +kernel
def t165026 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165026_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,6,8,0,2,5] [12] [] t165026 = true := by
  decide +kernel
def t165025 : CertTree := (.conflictDup 3 5 8 11)
theorem t165025_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,6,8,12,2,5] [] [] t165025 = true := by
  decide +kernel
def t165024 : CertTree := (.conflictDup 1 4 5 8)
theorem t165024_ok : checkTreeNode 12 85 13 [1,3,12,10,9,11,6,8,0,2,5] [] [] t165024 = true := by
  decide +kernel
def t165023 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165023_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,6,8,0,2,5] [12] [] t165023 = true := by
  decide +kernel
def t165022 : CertTree := (.conflictDup 6 8 8 10)
theorem t165022_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,6,8,12,2,5] [] [] t165022 = true := by
  decide +kernel
def t165021 : CertTree := (.conflictDup 1 4 5 8)
theorem t165021_ok : checkTreeNode 12 85 13 [1,3,12,9,11,10,6,8,0,2,5] [] [] t165021 = true := by
  decide +kernel
def t165020 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165020_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,6,8,0,2,5] [12] [] t165020 = true := by
  decide +kernel
def t165019 : CertTree := (.conflictDup 3 5 8 11)
theorem t165019_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,6,8,12,2,5] [] [] t165019 = true := by
  decide +kernel
def t165018 : CertTree := (.conflictDup 0 4 5 8)
theorem t165018_ok : checkTreeNode 12 85 13 [1,3,12,9,10,11,6,8,0,2,5] [] [] t165018 = true := by
  decide +kernel
def t165017 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165017_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,6,8,0,2,5] [12] [] t165017 = true := by
  decide +kernel
def t165016 : CertTree := (.conflictDup 4 6 6 8)
theorem t165016_ok : checkTreeNode 12 85 13 [1,3,0,0,10,8,6,12,9,2,5] [] [] t165016 = true := by
  decide +kernel
def t165015 : CertTree := (.branch false t190425 [(2,t190426),(7,t190427)])
theorem t165015_ok : checkTreeNode 12 85 13 [1,3,0,12,10,8,6,0,9,2,5] [] [] t165015 = true := by
  dsimp only [t165015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190425_ok,t190426_ok,t190427_ok]
  decide +kernel
def t165014 : CertTree := (.conflictDup 0 3 8 11)
theorem t165014_ok : checkTreeNode 12 85 13 [1,3,12,0,10,8,6,0,9,2,5] [] [] t165014 = true := by
  decide +kernel
def t165013 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t165013_ok : checkTreeNode 12 85 13 [1,3,0,0,10,8,6,0,9,2,5] [12] [] t165013 = true := by
  decide +kernel
def t165012 : CertTree := (.branch false t190422 [(2,t190423),(4,t190424)])
theorem t165012_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,6,12,9,2,5] [] [] t165012 = true := by
  dsimp only [t165012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190422_ok,t190423_ok,t190424_ok]
  decide +kernel
def t165011 : CertTree := (.branch false t190419 [(2,t190420),(7,t190421)])
theorem t165011_ok : checkTreeNode 12 85 13 [1,3,0,10,12,8,6,0,9,2,5] [] [] t165011 = true := by
  dsimp only [t165011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190419_ok,t190420_ok,t190421_ok]
  decide +kernel
def t165010 : CertTree := (.conflictDup 0 3 8 11)
theorem t165010_ok : checkTreeNode 12 85 13 [1,3,12,10,0,8,6,0,9,2,5] [] [] t165010 = true := by
  decide +kernel
def t165009 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165009_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,6,0,9,2,5] [12] [] t165009 = true := by
  decide +kernel
def t165008 : CertTree := (.conflictDup 5 7 8 10)
theorem t165008_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,6,9,12,2,5] [] [] t165008 = true := by
  decide +kernel
def t165007 : CertTree := (.conflictDup 1 3 6 8)
theorem t165007_ok : checkTreeNode 12 85 13 [1,3,12,11,10,8,6,9,0,2,5] [] [] t165007 = true := by
  decide +kernel
def t165006 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165006_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,6,9,0,2,5] [12] [] t165006 = true := by
  decide +kernel
def t165005 : CertTree := (.conflictDup 4 6 8 11)
theorem t165005_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,6,9,12,2,5] [] [] t165005 = true := by
  decide +kernel
def t165004 : CertTree := (.conflictDup 1 3 6 8)
theorem t165004_ok : checkTreeNode 12 85 13 [1,3,12,10,11,8,6,9,0,2,5] [] [] t165004 = true := by
  decide +kernel
def t165003 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165003_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,6,9,0,2,5] [12] [] t165003 = true := by
  decide +kernel
def t165002 : CertTree := (.conflictDup 5 7 8 10)
theorem t165002_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,6,10,12,2,5] [] [] t165002 = true := by
  decide +kernel
def t165001 : CertTree := (.conflictDup 0 3 6 8)
theorem t165001_ok : checkTreeNode 12 85 13 [1,3,12,11,9,8,6,10,0,2,5] [] [] t165001 = true := by
  decide +kernel
def t165000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165000_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,6,10,0,2,5] [12] [] t165000 = true := by
  decide +kernel
def t164999 : CertTree := (.conflictDup 6 8 8 11)
theorem t164999_ok : checkTreeNode 12 85 13 [1,3,0,10,9,8,6,12,11,2,5] [] [] t164999 = true := by
  decide +kernel
def t164998 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t164998_ok : checkTreeNode 12 85 13 [1,3,12,10,9,8,6,0,11,2,5] [] [] t164998 = true := by
  decide +kernel
def t164997 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164997_ok : checkTreeNode 12 85 13 [1,3,0,10,9,8,6,0,11,2,5] [12] [] t164997 = true := by
  decide +kernel
def t164996 : CertTree := (.branch false t190416 [(2,t190417),(7,t190418)])
theorem t164996_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,0,10,2,5] [] [] t164996 = true := by
  dsimp only [t164996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190416_ok,t190417_ok,t190418_ok]
  decide +kernel
def t164995 : CertTree := (.conflictDup 3 5 7 9)
theorem t164995_ok : checkTreeNode 12 85 13 [1,3,0,9,12,8,6,10,11,2,5] [] [] t164995 = true := by
  decide +kernel
def t164994 : CertTree := (.conflictDup 2 4 7 9)
theorem t164994_ok : checkTreeNode 12 85 13 [1,3,12,9,0,8,6,10,11,2,5] [] [] t164994 = true := by
  decide +kernel
def t164993 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164993_ok : checkTreeNode 12 85 13 [1,3,0,9,0,8,6,10,11,2,5] [12] [] t164993 = true := by
  decide +kernel
def t164992 : CertTree := (.conflictDup 4 6 8 11)
theorem t164992_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,10,12,2,5] [] [] t164992 = true := by
  decide +kernel
def t164991 : CertTree := (.conflictDup 0 3 6 8)
theorem t164991_ok : checkTreeNode 12 85 13 [1,3,12,9,11,8,6,10,0,2,5] [] [] t164991 = true := by
  decide +kernel
def t164990 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164990_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,6,10,0,2,5] [12] [] t164990 = true := by
  decide +kernel
def t164989 : CertTree := (.conflictDup 3 5 8 11)
theorem t164989_ok : checkTreeNode 12 85 13 [1,3,0,9,10,8,6,11,12,2,5] [] [] t164989 = true := by
  decide +kernel
def t164988 : CertTree := (.conflictDup 0 4 5 8)
theorem t164988_ok : checkTreeNode 12 85 13 [1,3,12,9,10,8,6,11,0,2,5] [] [] t164988 = true := by
  decide +kernel
def t164987 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164987_ok : checkTreeNode 12 85 13 [1,3,0,9,10,8,6,11,0,2,5] [12] [] t164987 = true := by
  decide +kernel
def t164986 : CertTree := (.conflictDup 3 5 6 8)
theorem t164986_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,6,12,9,2,5] [] [] t164986 = true := by
  decide +kernel
def t164985 : CertTree := (.conflictDup 3 5 5 7)
theorem t164985_ok : checkTreeNode 12 85 13 [1,3,0,10,8,12,6,0,9,2,5] [] [] t164985 = true := by
  decide +kernel
def t164984 : CertTree := (.conflictDup 0 3 8 11)
theorem t164984_ok : checkTreeNode 12 85 13 [1,3,12,10,8,0,6,0,9,2,5] [] [] t164984 = true := by
  decide +kernel
def t164983 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164983_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,6,0,9,2,5] [12] [] t164983 = true := by
  decide +kernel
def t164982 : CertTree := (.conflictDup 3 5 8 11)
theorem t164982_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,6,9,12,2,5] [] [] t164982 = true := by
  decide +kernel
def t164981 : CertTree := (.conflictDup 1 3 6 8)
theorem t164981_ok : checkTreeNode 12 85 13 [1,3,12,11,8,10,6,9,0,2,5] [] [] t164981 = true := by
  decide +kernel
def t164980 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164980_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,6,9,0,2,5] [12] [] t164980 = true := by
  decide +kernel
def t164979 : CertTree := (.conflictDup 4 6 8 11)
theorem t164979_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,9,12,2,5] [] [] t164979 = true := by
  decide +kernel
def t164978 : CertTree := (.conflictDup 1 3 6 8)
theorem t164978_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,6,9,0,2,5] [] [] t164978 = true := by
  decide +kernel
def t164977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164977_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,9,0,2,5] [12] [] t164977 = true := by
  decide +kernel
def t164976 : CertTree := (.conflictDup 4 6 8 11)
theorem t164976_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,6,9,12,2,5] [] [] t164976 = true := by
  decide +kernel
def t164975 : CertTree := (.conflictDup 0 4 5 8)
theorem t164975_ok : checkTreeNode 12 85 13 [1,3,10,12,8,11,6,9,0,2,5] [] [] t164975 = true := by
  decide +kernel
def t164974 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164974_ok : checkTreeNode 12 85 13 [1,3,10,0,8,11,6,9,0,2,5] [12] [] t164974 = true := by
  decide +kernel
def t164973 : CertTree := (.conflictDup 3 5 8 11)
theorem t164973_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,6,9,12,2,5] [] [] t164973 = true := by
  decide +kernel
def t164972 : CertTree := (.advance 1 3 t190415)
theorem t164972_ok : checkTreeNode 12 85 13 [1,3,10,11,8,12,6,9,0,2,5] [] [] t164972 = true := by
  dsimp only [t164972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190415_ok]
  decide +kernel
def t164971 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t164971_ok : checkTreeNode 12 85 13 [1,3,10,11,8,0,6,9,0,2,5] [12] [] t164971 = true := by
  decide +kernel
def t164970 : CertTree := (.conflictDup 3 5 8 11)
theorem t164970_ok : checkTreeNode 12 85 13 [1,3,0,11,8,9,6,10,12,2,5] [] [] t164970 = true := by
  decide +kernel
def t164969 : CertTree := (.conflictDup 0 3 6 8)
theorem t164969_ok : checkTreeNode 12 85 13 [1,3,12,11,8,9,6,10,0,2,5] [] [] t164969 = true := by
  decide +kernel
def t164968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164968_ok : checkTreeNode 12 85 13 [1,3,0,11,8,9,6,10,0,2,5] [12] [] t164968 = true := by
  decide +kernel
def t164967 : CertTree := (.conflictDup 3 5 8 11)
theorem t164967_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,6,0,12,2,5] [] [] t164967 = true := by
  decide +kernel
def t164966 : CertTree := (.advance 1 3 t190414)
theorem t164966_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,6,12,0,2,5] [] [] t164966 = true := by
  dsimp only [t164966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190414_ok]
  decide +kernel
def t164965 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t164965_ok : checkTreeNode 12 85 13 [1,3,10,11,8,9,6,0,0,2,5] [12] [] t164965 = true := by
  decide +kernel
def t164964 : CertTree := (.conflictDup 5 7 8 11)
theorem t164964_ok : checkTreeNode 12 85 13 [1,3,0,9,8,12,6,10,11,2,5] [] [] t164964 = true := by
  decide +kernel
def t164963 : CertTree := (.conflictDup 2 4 7 9)
theorem t164963_ok : checkTreeNode 12 85 13 [1,3,12,9,8,0,6,10,11,2,5] [] [] t164963 = true := by
  decide +kernel
def t164962 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164962_ok : checkTreeNode 12 85 13 [1,3,0,9,8,0,6,10,11,2,5] [12] [] t164962 = true := by
  decide +kernel
def t164961 : CertTree := (.conflictDup 1 3 8 10)
theorem t164961_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,6,10,12,2,5] [] [] t164961 = true := by
  decide +kernel
def t164960 : CertTree := (.conflictDup 2 5 5 8)
theorem t164960_ok : checkTreeNode 12 85 13 [1,3,11,9,8,12,6,10,0,2,5] [] [] t164960 = true := by
  decide +kernel
def t164959 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t164959_ok : checkTreeNode 12 85 13 [1,3,11,9,8,0,6,10,0,2,5] [12] [] t164959 = true := by
  decide +kernel
def t164958 : CertTree := (.advance 0 3 t190413)
theorem t164958_ok : checkTreeNode 12 85 13 [1,3,9,11,8,0,6,10,0,2,5] [] [] t164958 = true := by
  dsimp only [t164958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190413_ok]
  decide +kernel
def t164957 : CertTree := (.advance 0 3 t190412)
theorem t164957_ok : checkTreeNode 12 85 13 [1,3,9,10,8,0,6,11,0,2,5] [] [] t164957 = true := by
  dsimp only [t164957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190412_ok]
  decide +kernel
def t128174 : CertTree := (.conflictDup 4 6 7 9)
theorem t128174_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,6,8,11,2,5] [] [] t128174 = true := by
  decide +kernel
def t128173 : CertTree := (.branch false t165032 [(2,t165033),(8,t165034)])
theorem t128173_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,6,8,0,2,5] [] [] t128173 = true := by
  dsimp only [t128173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165032_ok,t165033_ok,t165034_ok]
  decide +kernel
def t128172 : CertTree := (.conflictDup 1 3 6 8)
theorem t128172_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,6,8,0,2,5] [] [] t128172 = true := by
  decide +kernel
def t128171 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128171_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,6,8,0,2,5] [11] [] t128171 = true := by
  decide +kernel
def t128170 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t128170_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,6,8,11,2,5] [] [] t128170 = true := by
  decide +kernel
def t128169 : CertTree := (.branch false t165029 [(2,t165030),(8,t165031)])
theorem t128169_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,6,8,0,2,5] [] [] t128169 = true := by
  dsimp only [t128169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165029_ok,t165030_ok,t165031_ok]
  decide +kernel
def t128168 : CertTree := (.conflictDup 1 3 6 8)
theorem t128168_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,6,8,0,2,5] [] [] t128168 = true := by
  decide +kernel
def t128167 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128167_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,6,8,0,2,5] [11] [] t128167 = true := by
  decide +kernel
def t128166 : CertTree := (.conflictDup 4 6 7 9)
theorem t128166_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,6,8,11,2,5] [] [] t128166 = true := by
  decide +kernel
def t128165 : CertTree := (.branch false t165026 [(2,t165027),(8,t165028)])
theorem t128165_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,6,8,0,2,5] [] [] t128165 = true := by
  dsimp only [t128165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165026_ok,t165027_ok,t165028_ok]
  decide +kernel
def t128164 : CertTree := (.conflictDup 1 3 6 8)
theorem t128164_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,6,8,0,2,5] [] [] t128164 = true := by
  decide +kernel
def t128163 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128163_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,6,8,0,2,5] [11] [] t128163 = true := by
  decide +kernel
def t128162 : CertTree := (.conflictDup 3 5 7 9)
theorem t128162_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,6,8,11,2,5] [] [] t128162 = true := by
  decide +kernel
def t128161 : CertTree := (.branch false t165023 [(2,t165024),(8,t165025)])
theorem t128161_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,6,8,0,2,5] [] [] t128161 = true := by
  dsimp only [t128161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165023_ok,t165024_ok,t165025_ok]
  decide +kernel
def t128160 : CertTree := (.conflictDup 1 3 6 8)
theorem t128160_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,6,8,0,2,5] [] [] t128160 = true := by
  decide +kernel
def t128159 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128159_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,6,8,0,2,5] [11] [] t128159 = true := by
  decide +kernel
def t128158 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t128158_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,6,8,11,2,5] [] [] t128158 = true := by
  decide +kernel
def t128157 : CertTree := (.branch false t165020 [(2,t165021),(8,t165022)])
theorem t128157_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,6,8,0,2,5] [] [] t128157 = true := by
  dsimp only [t128157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165020_ok,t165021_ok,t165022_ok]
  decide +kernel
def t128156 : CertTree := (.conflictDup 1 3 6 8)
theorem t128156_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,6,8,0,2,5] [] [] t128156 = true := by
  decide +kernel
def t128155 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128155_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,6,8,0,2,5] [11] [] t128155 = true := by
  decide +kernel
def t128154 : CertTree := (.conflictDup 3 5 7 9)
theorem t128154_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,6,8,11,2,5] [] [] t128154 = true := by
  decide +kernel
def t128153 : CertTree := (.branch false t165017 [(2,t165018),(8,t165019)])
theorem t128153_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,6,8,0,2,5] [] [] t128153 = true := by
  dsimp only [t128153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165017_ok,t165018_ok,t165019_ok]
  decide +kernel
def t128152 : CertTree := (.conflictDup 1 3 6 8)
theorem t128152_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,6,8,0,2,5] [] [] t128152 = true := by
  decide +kernel
def t128151 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128151_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,6,8,0,2,5] [11] [] t128151 = true := by
  decide +kernel
def t128150 : CertTree := (.branch false t165013 [(2,t165014),(3,t165015),(7,t165016)])
theorem t128150_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,6,0,9,2,5] [] [] t128150 = true := by
  dsimp only [t128150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165013_ok,t165014_ok,t165015_ok,t165016_ok]
  decide +kernel
def t128149 : CertTree := (.branch false t165009 [(2,t165010),(4,t165011),(7,t165012)])
theorem t128149_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,6,0,9,2,5] [] [] t128149 = true := by
  dsimp only [t128149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165009_ok,t165010_ok,t165011_ok,t165012_ok]
  decide +kernel
def t128148 : CertTree := (.conflictDup 4 6 8 11)
theorem t128148_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,6,9,11,2,5] [] [] t128148 = true := by
  decide +kernel
def t128147 : CertTree := (.branch false t165006 [(2,t165007),(8,t165008)])
theorem t128147_ok : checkTreeNode 12 85 12 [1,3,0,11,10,8,6,9,0,2,5] [] [] t128147 = true := by
  dsimp only [t128147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165006_ok,t165007_ok,t165008_ok]
  decide +kernel
def t128146 : CertTree := (.conflictDup 0 3 6 8)
theorem t128146_ok : checkTreeNode 12 85 12 [1,3,11,0,10,8,6,9,0,2,5] [] [] t128146 = true := by
  decide +kernel
def t128145 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128145_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,6,9,0,2,5] [11] [] t128145 = true := by
  decide +kernel
def t128144 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t128144_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,6,9,11,2,5] [] [] t128144 = true := by
  decide +kernel
def t128143 : CertTree := (.branch false t165003 [(2,t165004),(8,t165005)])
theorem t128143_ok : checkTreeNode 12 85 12 [1,3,0,10,11,8,6,9,0,2,5] [] [] t128143 = true := by
  dsimp only [t128143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165003_ok,t165004_ok,t165005_ok]
  decide +kernel
def t128142 : CertTree := (.conflictDup 0 3 6 8)
theorem t128142_ok : checkTreeNode 12 85 12 [1,3,11,10,0,8,6,9,0,2,5] [] [] t128142 = true := by
  decide +kernel
def t128141 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128141_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,6,9,0,2,5] [11] [] t128141 = true := by
  decide +kernel
def t128140 : CertTree := (.conflictDup 4 7 7 10)
theorem t128140_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,6,10,11,2,5] [] [] t128140 = true := by
  decide +kernel
def t128139 : CertTree := (.branch false t165000 [(2,t165001),(8,t165002)])
theorem t128139_ok : checkTreeNode 12 85 12 [1,3,0,11,9,8,6,10,0,2,5] [] [] t128139 = true := by
  dsimp only [t128139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165000_ok,t165001_ok,t165002_ok]
  decide +kernel
def t128138 : CertTree := (.conflictDup 1 3 5 7)
theorem t128138_ok : checkTreeNode 12 85 12 [1,3,11,0,9,8,6,10,0,2,5] [] [] t128138 = true := by
  decide +kernel
def t128137 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128137_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,6,10,0,2,5] [11] [] t128137 = true := by
  decide +kernel
def t128136 : CertTree := (.branch false t164997 [(2,t164998),(7,t164999)])
theorem t128136_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,6,0,11,2,5] [] [] t128136 = true := by
  dsimp only [t128136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164997_ok,t164998_ok,t164999_ok]
  decide +kernel
def t128135 : CertTree := (.conflictDup 4 6 6 8)
theorem t128135_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,6,11,0,2,5] [] [] t128135 = true := by
  decide +kernel
def t128134 : CertTree := (.conflictDup 1 3 5 7)
theorem t128134_ok : checkTreeNode 12 85 12 [1,3,11,10,9,8,6,0,0,2,5] [] [] t128134 = true := by
  decide +kernel
def t128133 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128133_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,6,0,0,2,5] [11] [] t128133 = true := by
  decide +kernel
def t128132 : CertTree := (.conflictDup 6 8 8 11)
theorem t128132_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,11,10,2,5] [] [] t128132 = true := by
  decide +kernel
def t128131 : CertTree := (.advance 8 10 t164996)
theorem t128131_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,6,0,10,2,5] [] [] t128131 = true := by
  dsimp only [t128131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164996_ok]
  decide +kernel
def t128130 : CertTree := (.conflictDup 1 3 5 7)
theorem t128130_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,6,0,10,2,5] [] [] t128130 = true := by
  decide +kernel
def t128129 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128129_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,0,10,2,5] [11] [] t128129 = true := by
  decide +kernel
def t128128 : CertTree := (.branch false t164993 [(2,t164994),(4,t164995)])
theorem t128128_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,10,11,2,5] [] [] t128128 = true := by
  dsimp only [t128128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164993_ok,t164994_ok,t164995_ok]
  decide +kernel
def t128127 : CertTree := (.branch false t164990 [(2,t164991),(8,t164992)])
theorem t128127_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,6,10,0,2,5] [] [] t128127 = true := by
  dsimp only [t128127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164990_ok,t164991_ok,t164992_ok]
  decide +kernel
def t128126 : CertTree := (.conflictDup 0 4 5 8)
theorem t128126_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,6,10,0,2,5] [] [] t128126 = true := by
  decide +kernel
def t128125 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128125_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,6,10,0,2,5] [11] [] t128125 = true := by
  decide +kernel
def t128124 : CertTree := (.conflictDup 4 6 8 11)
theorem t128124_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,6,0,11,2,5] [] [] t128124 = true := by
  decide +kernel
def t128123 : CertTree := (.branch false t164987 [(2,t164988),(8,t164989)])
theorem t128123_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,6,11,0,2,5] [] [] t128123 = true := by
  dsimp only [t128123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164987_ok,t164988_ok,t164989_ok]
  decide +kernel
def t128122 : CertTree := (.conflictDup 1 3 5 7)
theorem t128122_ok : checkTreeNode 12 85 12 [1,3,11,9,10,8,6,0,0,2,5] [] [] t128122 = true := by
  decide +kernel
def t128121 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128121_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,6,0,0,2,5] [11] [] t128121 = true := by
  decide +kernel
def t128120 : CertTree := (.branch false t164983 [(2,t164984),(5,t164985),(7,t164986)])
theorem t128120_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,0,9,2,5] [] [] t128120 = true := by
  dsimp only [t128120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164983_ok,t164984_ok,t164985_ok,t164986_ok]
  decide +kernel
def t128119 : CertTree := (.conflictDup 5 7 8 11)
theorem t128119_ok : checkTreeNode 12 85 12 [1,3,0,0,8,11,6,9,10,2,5] [] [] t128119 = true := by
  decide +kernel
def t128118 : CertTree := (.conflictDup 3 5 7 9)
theorem t128118_ok : checkTreeNode 12 85 12 [1,3,0,11,8,0,6,9,10,2,5] [] [] t128118 = true := by
  decide +kernel
def t128117 : CertTree := (.conflictDup 0 3 6 8)
theorem t128117_ok : checkTreeNode 12 85 12 [1,3,11,0,8,0,6,9,10,2,5] [] [] t128117 = true := by
  decide +kernel
def t128116 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t128116_ok : checkTreeNode 12 85 12 [1,3,0,0,8,0,6,9,10,2,5] [11] [] t128116 = true := by
  decide +kernel
def t128115 : CertTree := (.conflictDup 4 6 8 11)
theorem t128115_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,9,11,2,5] [] [] t128115 = true := by
  decide +kernel
def t128114 : CertTree := (.branch false t164980 [(2,t164981),(8,t164982)])
theorem t128114_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,6,9,0,2,5] [] [] t128114 = true := by
  dsimp only [t128114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164980_ok,t164981_ok,t164982_ok]
  decide +kernel
def t128113 : CertTree := (.conflictDup 0 3 6 8)
theorem t128113_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,6,9,0,2,5] [] [] t128113 = true := by
  decide +kernel
def t128112 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128112_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,9,0,2,5] [11] [] t128112 = true := by
  decide +kernel
def t128111 : CertTree := (.conflictDup 3 5 8 11)
theorem t128111_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,9,11,2,5] [] [] t128111 = true := by
  decide +kernel
def t128110 : CertTree := (.branch false t164977 [(2,t164978),(8,t164979)])
theorem t128110_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,6,9,0,2,5] [] [] t128110 = true := by
  dsimp only [t128110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164977_ok,t164978_ok,t164979_ok]
  decide +kernel
def t128109 : CertTree := (.conflictDup 0 3 6 8)
theorem t128109_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,6,9,0,2,5] [] [] t128109 = true := by
  decide +kernel
def t128108 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128108_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,9,0,2,5] [11] [] t128108 = true := by
  decide +kernel
def t128107 : CertTree := (.conflictDup 1 3 8 10)
theorem t128107_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,6,9,11,2,5] [] [] t128107 = true := by
  decide +kernel
def t128106 : CertTree := (.branch false t164974 [(3,t164975),(8,t164976)])
theorem t128106_ok : checkTreeNode 12 85 12 [1,3,10,0,8,11,6,9,0,2,5] [] [] t128106 = true := by
  dsimp only [t128106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164974_ok,t164975_ok,t164976_ok]
  decide +kernel
def t128105 : CertTree := (.branch false t164971 [(5,t164972),(8,t164973)])
theorem t128105_ok : checkTreeNode 12 85 12 [1,3,10,11,8,0,6,9,0,2,5] [] [] t128105 = true := by
  dsimp only [t128105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164971_ok,t164972_ok,t164973_ok]
  decide +kernel
def t128104 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128104_ok : checkTreeNode 12 85 12 [1,3,10,0,8,0,6,9,0,2,5] [11] [] t128104 = true := by
  decide +kernel
def t128103 : CertTree := (.conflictDup 4 7 7 10)
theorem t128103_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,6,10,11,2,5] [] [] t128103 = true := by
  decide +kernel
def t128102 : CertTree := (.branch false t164968 [(2,t164969),(8,t164970)])
theorem t128102_ok : checkTreeNode 12 85 12 [1,3,0,11,8,9,6,10,0,2,5] [] [] t128102 = true := by
  dsimp only [t128102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164968_ok,t164969_ok,t164970_ok]
  decide +kernel
def t128101 : CertTree := (.conflictDup 0 3 5 7)
theorem t128101_ok : checkTreeNode 12 85 12 [1,3,11,0,8,9,6,10,0,2,5] [] [] t128101 = true := by
  decide +kernel
def t128100 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128100_ok : checkTreeNode 12 85 12 [1,3,0,0,8,9,6,10,0,2,5] [11] [] t128100 = true := by
  decide +kernel
def t128099 : CertTree := (.conflictDup 3 5 8 11)
theorem t128099_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,6,0,11,2,5] [] [] t128099 = true := by
  decide +kernel
def t128098 : CertTree := (.conflictDup 4 6 6 8)
theorem t128098_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,6,11,0,2,5] [] [] t128098 = true := by
  decide +kernel
def t128097 : CertTree := (.conflictDup 0 3 5 7)
theorem t128097_ok : checkTreeNode 12 85 12 [1,3,11,10,8,9,6,0,0,2,5] [] [] t128097 = true := by
  decide +kernel
def t128096 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128096_ok : checkTreeNode 12 85 12 [1,3,0,10,8,9,6,0,0,2,5] [11] [] t128096 = true := by
  decide +kernel
def t128095 : CertTree := (.conflictDup 1 3 8 10)
theorem t128095_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,6,0,11,2,5] [] [] t128095 = true := by
  decide +kernel
def t128094 : CertTree := (.conflictDup 4 6 6 8)
theorem t128094_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,6,11,0,2,5] [] [] t128094 = true := by
  decide +kernel
def t128093 : CertTree := (.branch false t164965 [(7,t164966),(8,t164967)])
theorem t128093_ok : checkTreeNode 12 85 12 [1,3,10,11,8,9,6,0,0,2,5] [] [] t128093 = true := by
  dsimp only [t128093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164965_ok,t164966_ok,t164967_ok]
  decide +kernel
def t128092 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t128092_ok : checkTreeNode 12 85 12 [1,3,10,0,8,9,6,0,0,2,5] [11] [] t128092 = true := by
  decide +kernel
def t128091 : CertTree := (.branch false t164962 [(2,t164963),(5,t164964)])
theorem t128091_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,6,10,11,2,5] [] [] t128091 = true := by
  dsimp only [t128091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164962_ok,t164963_ok,t164964_ok]
  decide +kernel
def t128090 : CertTree := (.conflictDup 3 5 5 7)
theorem t128090_ok : checkTreeNode 12 85 12 [1,3,0,9,8,11,6,10,0,2,5] [] [] t128090 = true := by
  decide +kernel
def t128089 : CertTree := (.branch false t164959 [(5,t164960),(8,t164961)])
theorem t128089_ok : checkTreeNode 12 85 12 [1,3,11,9,8,0,6,10,0,2,5] [] [] t128089 = true := by
  dsimp only [t128089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164959_ok,t164960_ok,t164961_ok]
  decide +kernel
def t128088 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128088_ok : checkTreeNode 12 85 12 [1,3,0,9,8,0,6,10,0,2,5] [11] [] t128088 = true := by
  decide +kernel
def t128087 : CertTree := (.conflictDup 4 6 8 11)
theorem t128087_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,6,0,11,2,5] [] [] t128087 = true := by
  decide +kernel
def t128086 : CertTree := (.conflictDup 3 5 6 8)
theorem t128086_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,6,11,0,2,5] [] [] t128086 = true := by
  decide +kernel
def t128085 : CertTree := (.conflictDup 0 4 4 7)
theorem t128085_ok : checkTreeNode 12 85 12 [1,3,11,9,8,10,6,0,0,2,5] [] [] t128085 = true := by
  decide +kernel
def t128084 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128084_ok : checkTreeNode 12 85 12 [1,3,0,9,8,10,6,0,0,2,5] [11] [] t128084 = true := by
  decide +kernel
def t128083 : CertTree := (.conflictDup 1 3 8 10)
theorem t128083_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,6,0,11,2,5] [] [] t128083 = true := by
  decide +kernel
def t128082 : CertTree := (.conflictDup 3 5 6 8)
theorem t128082_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,6,11,0,2,5] [] [] t128082 = true := by
  decide +kernel
def t128081 : CertTree := (.conflictDup 3 5 5 7)
theorem t128081_ok : checkTreeNode 12 85 12 [1,3,10,9,8,11,6,0,0,2,5] [] [] t128081 = true := by
  decide +kernel
def t128080 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t128080_ok : checkTreeNode 12 85 12 [1,3,10,9,8,0,6,0,0,2,5] [11] [] t128080 = true := by
  decide +kernel
def t128079 : CertTree := (.conflictDup 0 3 8 10)
theorem t128079_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,6,10,11,2,5] [] [] t128079 = true := by
  decide +kernel
def t128078 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t128078_ok : checkTreeNode 12 85 12 [1,3,9,0,8,11,6,10,0,2,5] [] [] t128078 = true := by
  decide +kernel
def t128077 : CertTree := (.advance 1 3 t164958)
theorem t128077_ok : checkTreeNode 12 85 12 [1,3,9,11,8,0,6,10,0,2,5] [] [] t128077 = true := by
  dsimp only [t128077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164958_ok]
  decide +kernel
def t128076 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128076_ok : checkTreeNode 12 85 12 [1,3,9,0,8,0,6,10,0,2,5] [11] [] t128076 = true := by
  decide +kernel
def t128075 : CertTree := (.conflictDup 4 6 8 11)
theorem t128075_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,6,0,11,2,5] [] [] t128075 = true := by
  decide +kernel
def t128074 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t128074_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,6,11,0,2,5] [] [] t128074 = true := by
  decide +kernel
def t128073 : CertTree := (.conflictDup 0 4 4 7)
theorem t128073_ok : checkTreeNode 12 85 12 [1,3,9,11,8,10,6,0,0,2,5] [] [] t128073 = true := by
  decide +kernel
def t128072 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t128072_ok : checkTreeNode 12 85 12 [1,3,9,0,8,10,6,0,0,2,5] [11] [] t128072 = true := by
  decide +kernel
def t128071 : CertTree := (.conflictDup 3 5 8 11)
theorem t128071_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,6,0,11,2,5] [] [] t128071 = true := by
  decide +kernel
def t128070 : CertTree := (.advance 1 3 t164957)
theorem t128070_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,6,11,0,2,5] [] [] t128070 = true := by
  dsimp only [t128070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164957_ok]
  decide +kernel
def t128069 : CertTree := (.conflictDup 2 4 4 6)
theorem t128069_ok : checkTreeNode 12 85 12 [1,3,9,10,8,11,6,0,0,2,5] [] [] t128069 = true := by
  decide +kernel
def t128068 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t128068_ok : checkTreeNode 12 85 12 [1,3,9,10,8,0,6,0,0,2,5] [11] [] t128068 = true := by
  decide +kernel
def t90807 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t90807_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,6,8,10,2,5] [] [] t90807 = true := by
  decide +kernel
def t90806 : CertTree := (.branch false t128171 [(2,t128172),(3,t128173),(8,t128174)])
theorem t90806_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,6,8,0,2,5] [] [] t90806 = true := by
  dsimp only [t90806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128171_ok,t128172_ok,t128173_ok,t128174_ok]
  decide +kernel
def t90805 : CertTree := (.branch false t128167 [(2,t128168),(4,t128169),(8,t128170)])
theorem t90805_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,6,8,0,2,5] [] [] t90805 = true := by
  dsimp only [t90805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128167_ok,t128168_ok,t128169_ok,t128170_ok]
  decide +kernel
def t90804 : CertTree := (.conflictDup 0 3 6 8)
theorem t90804_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,6,8,0,2,5] [] [] t90804 = true := by
  decide +kernel
def t90803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90803_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,6,8,0,2,5] [10] [] t90803 = true := by
  decide +kernel
def t90802 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t90802_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,8,10,2,5] [] [] t90802 = true := by
  decide +kernel
def t90801 : CertTree := (.branch false t128163 [(2,t128164),(3,t128165),(8,t128166)])
theorem t90801_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,6,8,0,2,5] [] [] t90801 = true := by
  dsimp only [t90801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128163_ok,t128164_ok,t128165_ok,t128166_ok]
  decide +kernel
def t90800 : CertTree := (.branch false t128159 [(2,t128160),(5,t128161),(8,t128162)])
theorem t90800_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,6,8,0,2,5] [] [] t90800 = true := by
  dsimp only [t90800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128159_ok,t128160_ok,t128161_ok,t128162_ok]
  decide +kernel
def t90799 : CertTree := (.conflictDup 0 3 6 8)
theorem t90799_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,6,8,0,2,5] [] [] t90799 = true := by
  decide +kernel
def t90798 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90798_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,6,8,0,2,5] [10] [] t90798 = true := by
  decide +kernel
def t90797 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t90797_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,8,10,2,5] [] [] t90797 = true := by
  decide +kernel
def t90796 : CertTree := (.branch false t128155 [(2,t128156),(4,t128157),(8,t128158)])
theorem t90796_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,6,8,0,2,5] [] [] t90796 = true := by
  dsimp only [t90796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128155_ok,t128156_ok,t128157_ok,t128158_ok]
  decide +kernel
def t90795 : CertTree := (.branch false t128151 [(2,t128152),(5,t128153),(8,t128154)])
theorem t90795_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,6,8,0,2,5] [] [] t90795 = true := by
  dsimp only [t90795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128151_ok,t128152_ok,t128153_ok,t128154_ok]
  decide +kernel
def t90794 : CertTree := (.conflictDup 0 3 6 8)
theorem t90794_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,6,8,0,2,5] [] [] t90794 = true := by
  decide +kernel
def t90793 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90793_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,6,8,0,2,5] [10] [] t90793 = true := by
  decide +kernel
def t90792 : CertTree := (.conflictDup 6 8 8 11)
theorem t90792_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,10,9,2,5] [] [] t90792 = true := by
  decide +kernel
def t90791 : CertTree := (.advance 8 10 t128150)
theorem t90791_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,6,0,9,2,5] [] [] t90791 = true := by
  dsimp only [t90791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128150_ok]
  decide +kernel
def t90790 : CertTree := (.advance 8 10 t128149)
theorem t90790_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,6,0,9,2,5] [] [] t90790 = true := by
  dsimp only [t90790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128149_ok]
  decide +kernel
def t90789 : CertTree := (.conflictDup 0 3 5 7)
theorem t90789_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,6,0,9,2,5] [] [] t90789 = true := by
  decide +kernel
def t90788 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t90788_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,0,9,2,5] [10] [] t90788 = true := by
  decide +kernel
def t90787 : CertTree := (.dual 5 [(1,p 0x3cd24418818c2)] [])
theorem t90787_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,9,10,2,5] [] [] t90787 = true := by
  decide +kernel
def t90786 : CertTree := (.branch false t128145 [(2,t128146),(3,t128147),(8,t128148)])
theorem t90786_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,6,9,0,2,5] [] [] t90786 = true := by
  dsimp only [t90786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128145_ok,t128146_ok,t128147_ok,t128148_ok]
  decide +kernel
def t90785 : CertTree := (.branch false t128141 [(2,t128142),(4,t128143),(8,t128144)])
theorem t90785_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,6,9,0,2,5] [] [] t90785 = true := by
  dsimp only [t90785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128141_ok,t128142_ok,t128143_ok,t128144_ok]
  decide +kernel
def t90784 : CertTree := (.conflictDup 0 3 5 7)
theorem t90784_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,6,9,0,2,5] [] [] t90784 = true := by
  decide +kernel
def t90783 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90783_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,9,0,2,5] [10] [] t90783 = true := by
  decide +kernel
def t90782 : CertTree := (.conflictDup 4 6 8 11)
theorem t90782_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,6,0,10,2,5] [] [] t90782 = true := by
  decide +kernel
def t90781 : CertTree := (.branch false t128137 [(2,t128138),(3,t128139),(8,t128140)])
theorem t90781_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,6,10,0,2,5] [] [] t90781 = true := by
  dsimp only [t90781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128137_ok,t128138_ok,t128139_ok,t128140_ok]
  decide +kernel
def t90780 : CertTree := (.branch false t128133 [(2,t128134),(7,t128135),(8,t128136)])
theorem t90780_ok : checkTreeNode 12 85 11 [1,3,0,10,9,8,6,0,0,2,5] [] [] t90780 = true := by
  dsimp only [t90780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128133_ok,t128134_ok,t128135_ok,t128136_ok]
  decide +kernel
def t90779 : CertTree := (.conflictDup 0 3 5 7)
theorem t90779_ok : checkTreeNode 12 85 11 [1,3,10,0,9,8,6,0,0,2,5] [] [] t90779 = true := by
  decide +kernel
def t90778 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90778_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,6,0,0,2,5] [10] [] t90778 = true := by
  decide +kernel
def t90777 : CertTree := (.branch false t128129 [(2,t128130),(4,t128131),(7,t128132)])
theorem t90777_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,6,0,10,2,5] [] [] t90777 = true := by
  dsimp only [t90777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128129_ok,t128130_ok,t128131_ok,t128132_ok]
  decide +kernel
def t90776 : CertTree := (.branch false t128125 [(2,t128126),(4,t128127),(8,t128128)])
theorem t90776_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,6,10,0,2,5] [] [] t90776 = true := by
  dsimp only [t90776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128125_ok,t128126_ok,t128127_ok,t128128_ok]
  decide +kernel
def t90775 : CertTree := (.branch false t128121 [(2,t128122),(7,t128123),(8,t128124)])
theorem t90775_ok : checkTreeNode 12 85 11 [1,3,0,9,10,8,6,0,0,2,5] [] [] t90775 = true := by
  dsimp only [t90775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128121_ok,t128122_ok,t128123_ok,t128124_ok]
  decide +kernel
def t90774 : CertTree := (.conflictDup 0 3 5 7)
theorem t90774_ok : checkTreeNode 12 85 11 [1,3,10,9,0,8,6,0,0,2,5] [] [] t90774 = true := by
  decide +kernel
def t90773 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90773_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,6,0,0,2,5] [10] [] t90773 = true := by
  decide +kernel
def t90772 : CertTree := (.conflictDup 6 8 8 11)
theorem t90772_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,10,9,2,5] [] [] t90772 = true := by
  decide +kernel
def t90771 : CertTree := (.conflictDup 5 7 8 11)
theorem t90771_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,0,9,2,5] [] [] t90771 = true := by
  decide +kernel
def t90770 : CertTree := (.advance 8 10 t128120)
theorem t90770_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,0,9,2,5] [] [] t90770 = true := by
  dsimp only [t90770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128120_ok]
  decide +kernel
def t90769 : CertTree := (.dual 2 [(1,p 0x89083873182908)] [])
theorem t90769_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,0,9,2,5] [] [] t90769 = true := by
  decide +kernel
def t90768 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t90768_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,0,9,2,5] [10] [] t90768 = true := by
  decide +kernel
def t90767 : CertTree := (.branch false t128116 [(2,t128117),(3,t128118),(5,t128119)])
theorem t90767_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,9,10,2,5] [] [] t90767 = true := by
  dsimp only [t90767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128116_ok,t128117_ok,t128118_ok,t128119_ok]
  decide +kernel
def t90766 : CertTree := (.branch false t128112 [(2,t128113),(3,t128114),(8,t128115)])
theorem t90766_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,9,0,2,5] [] [] t90766 = true := by
  dsimp only [t90766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128112_ok,t128113_ok,t128114_ok,t128115_ok]
  decide +kernel
def t90765 : CertTree := (.branch false t128108 [(2,t128109),(5,t128110),(8,t128111)])
theorem t90765_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,9,0,2,5] [] [] t90765 = true := by
  dsimp only [t90765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128108_ok,t128109_ok,t128110_ok,t128111_ok]
  decide +kernel
def t90764 : CertTree := (.branch false t128104 [(3,t128105),(5,t128106),(8,t128107)])
theorem t90764_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,9,0,2,5] [] [] t90764 = true := by
  dsimp only [t90764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128104_ok,t128105_ok,t128106_ok,t128107_ok]
  decide +kernel
def t90763 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90763_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,9,0,2,5] [10] [] t90763 = true := by
  decide +kernel
def t90762 : CertTree := (.conflictDup 4 6 8 11)
theorem t90762_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,6,0,10,2,5] [] [] t90762 = true := by
  decide +kernel
def t90761 : CertTree := (.branch false t128100 [(2,t128101),(3,t128102),(8,t128103)])
theorem t90761_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,6,10,0,2,5] [] [] t90761 = true := by
  dsimp only [t90761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128100_ok,t128101_ok,t128102_ok,t128103_ok]
  decide +kernel
def t90760 : CertTree := (.branch false t128096 [(2,t128097),(7,t128098),(8,t128099)])
theorem t90760_ok : checkTreeNode 12 85 11 [1,3,0,10,8,9,6,0,0,2,5] [] [] t90760 = true := by
  dsimp only [t90760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128096_ok,t128097_ok,t128098_ok,t128099_ok]
  decide +kernel
def t90759 : CertTree := (.branch false t128092 [(3,t128093),(7,t128094),(8,t128095)])
theorem t90759_ok : checkTreeNode 12 85 11 [1,3,10,0,8,9,6,0,0,2,5] [] [] t90759 = true := by
  dsimp only [t90759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128092_ok,t128093_ok,t128094_ok,t128095_ok]
  decide +kernel
def t90758 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90758_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,6,0,0,2,5] [10] [] t90758 = true := by
  decide +kernel
def t90757 : CertTree := (.conflictDup 3 5 8 11)
theorem t90757_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,6,0,10,2,5] [] [] t90757 = true := by
  decide +kernel
def t90756 : CertTree := (.branch false t128088 [(2,t128089),(5,t128090),(8,t128091)])
theorem t90756_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,6,10,0,2,5] [] [] t90756 = true := by
  dsimp only [t90756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128088_ok,t128089_ok,t128090_ok,t128091_ok]
  decide +kernel
def t90755 : CertTree := (.branch false t128084 [(2,t128085),(7,t128086),(8,t128087)])
theorem t90755_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,6,0,0,2,5] [] [] t90755 = true := by
  dsimp only [t90755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128084_ok,t128085_ok,t128086_ok,t128087_ok]
  decide +kernel
def t90754 : CertTree := (.branch false t128080 [(5,t128081),(7,t128082),(8,t128083)])
theorem t90754_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,6,0,0,2,5] [] [] t90754 = true := by
  dsimp only [t90754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128080_ok,t128081_ok,t128082_ok,t128083_ok]
  decide +kernel
def t90753 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90753_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,6,0,0,2,5] [10] [] t90753 = true := by
  decide +kernel
def t90752 : CertTree := (.conflictDup 1 3 8 10)
theorem t90752_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,6,0,10,2,5] [] [] t90752 = true := by
  decide +kernel
def t90751 : CertTree := (.branch false t128076 [(3,t128077),(5,t128078),(8,t128079)])
theorem t90751_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,6,10,0,2,5] [] [] t90751 = true := by
  dsimp only [t90751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128076_ok,t128077_ok,t128078_ok,t128079_ok]
  decide +kernel
def t90750 : CertTree := (.branch false t128072 [(3,t128073),(7,t128074),(8,t128075)])
theorem t90750_ok : checkTreeNode 12 85 11 [1,3,9,0,8,10,6,0,0,2,5] [] [] t90750 = true := by
  dsimp only [t90750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128072_ok,t128073_ok,t128074_ok,t128075_ok]
  decide +kernel
def t90749 : CertTree := (.branch false t128068 [(5,t128069),(7,t128070),(8,t128071)])
theorem t90749_ok : checkTreeNode 12 85 11 [1,3,9,10,8,0,6,0,0,2,5] [] [] t90749 = true := by
  dsimp only [t90749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128068_ok,t128069_ok,t128070_ok,t128071_ok]
  decide +kernel
def t90748 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90748_ok : checkTreeNode 12 85 11 [1,3,9,0,8,0,6,0,0,2,5] [10] [] t90748 = true := by
  decide +kernel
def t54539 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t54539_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,8,9,2,5] [] [] t54539 = true := by
  decide +kernel
def t54538 : CertTree := (.branch false t90803 [(2,t90804),(3,t90805),(4,t90806),(8,t90807)])
theorem t54538_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,6,8,0,2,5] [] [] t54538 = true := by
  dsimp only [t54538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90803_ok,t90804_ok,t90805_ok,t90806_ok,t90807_ok]
  decide +kernel
def t54537 : CertTree := (.branch false t90798 [(2,t90799),(3,t90800),(5,t90801),(8,t90802)])
theorem t54537_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,6,8,0,2,5] [] [] t54537 = true := by
  dsimp only [t54537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90798_ok,t90799_ok,t90800_ok,t90801_ok,t90802_ok]
  decide +kernel
def t54536 : CertTree := (.branch false t90793 [(2,t90794),(4,t90795),(5,t90796),(8,t90797)])
theorem t54536_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,6,8,0,2,5] [] [] t54536 = true := by
  dsimp only [t54536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90793_ok,t90794_ok,t90795_ok,t90796_ok,t90797_ok]
  decide +kernel
def t54535 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t54535_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,6,8,0,2,5] [] [] t54535 = true := by
  decide +kernel
def t54534 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t54534_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,6,8,0,2,5] [9] [] t54534 = true := by
  decide +kernel
def t54533 : CertTree := (.branch false t90788 [(2,t90789),(3,t90790),(4,t90791),(7,t90792)])
theorem t54533_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,0,9,2,5] [] [] t54533 = true := by
  dsimp only [t54533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90788_ok,t90789_ok,t90790_ok,t90791_ok,t90792_ok]
  decide +kernel
def t54532 : CertTree := (.branch false t90783 [(2,t90784),(3,t90785),(4,t90786),(8,t90787)])
theorem t54532_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,9,0,2,5] [] [] t54532 = true := by
  dsimp only [t54532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90783_ok,t90784_ok,t90785_ok,t90786_ok,t90787_ok]
  decide +kernel
def t54531 : CertTree := (.branch false t90778 [(2,t90779),(3,t90780),(7,t90781),(8,t90782)])
theorem t54531_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,6,0,0,2,5] [] [] t54531 = true := by
  dsimp only [t54531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90778_ok,t90779_ok,t90780_ok,t90781_ok,t90782_ok]
  decide +kernel
def t54530 : CertTree := (.branch false t90773 [(2,t90774),(4,t90775),(7,t90776),(8,t90777)])
theorem t54530_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,6,0,0,2,5] [] [] t54530 = true := by
  dsimp only [t54530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90773_ok,t90774_ok,t90775_ok,t90776_ok,t90777_ok]
  decide +kernel
def t54529 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t54529_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,6,0,0,2,5] [] [] t54529 = true := by
  decide +kernel
def t54528 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t54528_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,0,0,2,5] [9] [] t54528 = true := by
  decide +kernel
def t54527 : CertTree := (.branch false t90768 [(2,t90769),(3,t90770),(5,t90771),(7,t90772)])
theorem t54527_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,0,9,2,5] [] [] t54527 = true := by
  dsimp only [t54527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90768_ok,t90769_ok,t90770_ok,t90771_ok,t90772_ok]
  decide +kernel
def t54526 : CertTree := (.branch false t90763 [(2,t90764),(3,t90765),(5,t90766),(8,t90767)])
theorem t54526_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,9,0,2,5] [] [] t54526 = true := by
  dsimp only [t54526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90763_ok,t90764_ok,t90765_ok,t90766_ok,t90767_ok]
  decide +kernel
def t54525 : CertTree := (.branch false t90758 [(2,t90759),(3,t90760),(7,t90761),(8,t90762)])
theorem t54525_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,6,0,0,2,5] [] [] t54525 = true := by
  dsimp only [t54525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90758_ok,t90759_ok,t90760_ok,t90761_ok,t90762_ok]
  decide +kernel
def t54524 : CertTree := (.branch false t90753 [(2,t90754),(5,t90755),(7,t90756),(8,t90757)])
theorem t54524_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,6,0,0,2,5] [] [] t54524 = true := by
  dsimp only [t54524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90753_ok,t90754_ok,t90755_ok,t90756_ok,t90757_ok]
  decide +kernel
def t54523 : CertTree := (.branch false t90748 [(3,t90749),(5,t90750),(7,t90751),(8,t90752)])
theorem t54523_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,6,0,0,2,5] [] [] t54523 = true := by
  dsimp only [t54523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90748_ok,t90749_ok,t90750_ok,t90751_ok,t90752_ok]
  decide +kernel
def t54522 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54522_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,0,0,2,5] [9] [] t54522 = true := by
  decide +kernel
def t29073 : CertTree := (.branch false t54534 [(2,t54535),(3,t54536),(4,t54537),(5,t54538),(8,t54539)])
theorem t29073_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,8,0,2,5] [] [] t29073 = true := by
  dsimp only [t29073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54534_ok,t54535_ok,t54536_ok,t54537_ok,t54538_ok,t54539_ok]
  decide +kernel
def t29072 : CertTree := (.branch false t54528 [(2,t54529),(3,t54530),(4,t54531),(7,t54532),(8,t54533)])
theorem t29072_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,6,0,0,2,5] [] [] t29072 = true := by
  dsimp only [t29072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54528_ok,t54529_ok,t54530_ok,t54531_ok,t54532_ok,t54533_ok]
  decide +kernel
def t29071 : CertTree := (.branch false t54522 [(2,t54523),(3,t54524),(5,t54525),(7,t54526),(8,t54527)])
theorem t29071_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,6,0,0,2,5] [] [] t29071 = true := by
  dsimp only [t29071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54522_ok,t54523_ok,t54524_ok,t54525_ok,t54526_ok,t54527_ok]
  decide +kernel
end Pure12L85
