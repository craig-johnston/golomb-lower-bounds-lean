import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229698 : CertTree := (.conflictDup 1 4 7 10)
theorem t229698_ok : checkTreeNode 11 72 17 [6,3,16,1,10,4,8,13,5,2] [] [] t229698 = true := by
  decide +kernel
def t229697 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229697_ok : checkTreeNode 11 72 17 [6,3,0,1,10,4,8,13,5,2] [16] [] t229697 = true := by
  decide +kernel
def t228221 : CertTree := (.branch false t229697 [(2,t229698)])
theorem t228221_ok : checkTreeNode 11 72 16 [6,3,0,1,10,4,8,13,5,2] [] [] t228221 = true := by
  dsimp only [t228221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229697_ok,t229698_ok]
  decide +kernel
def t228220 : CertTree := (.conflictDup 0 4 7 9)
theorem t228220_ok : checkTreeNode 11 72 16 [6,3,10,1,0,4,8,15,5,2] [] [] t228220 = true := by
  decide +kernel
def t228219 : CertTree := (.conflictDup 0 3 4 6)
theorem t228219_ok : checkTreeNode 11 72 16 [6,3,10,1,15,4,8,0,5,2] [] [] t228219 = true := by
  decide +kernel
def t228218 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t228218_ok : checkTreeNode 11 72 16 [6,3,10,1,0,4,8,0,5,2] [15] [] t228218 = true := by
  decide +kernel
def t225245 : CertTree := (.advance 3 6 t228221)
theorem t225245_ok : checkTreeNode 11 72 15 [6,3,0,1,10,4,8,13,5,2] [] [] t225245 = true := by
  dsimp only [t225245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228221_ok]
  decide +kernel
def t225244 : CertTree := (.branch false t228218 [(4,t228219),(7,t228220)])
theorem t225244_ok : checkTreeNode 11 72 15 [6,3,10,1,0,4,8,0,5,2] [] [] t225244 = true := by
  dsimp only [t225244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228218_ok,t228219_ok,t228220_ok]
  decide +kernel
def t219025 : CertTree := (.advance 4 6 t225245)
theorem t219025_ok : checkTreeNode 11 72 14 [6,3,0,1,10,4,8,13,5,2] [] [] t219025 = true := by
  dsimp only [t219025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225245_ok]
  decide +kernel
def t219024 : CertTree := (.conflictDup 0 3 4 7)
theorem t219024_ok : checkTreeNode 11 72 14 [6,3,13,1,10,4,8,0,5,2] [] [] t219024 = true := by
  decide +kernel
def t219023 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219023_ok : checkTreeNode 11 72 14 [6,3,0,1,10,4,8,0,5,2] [13] [] t219023 = true := by
  decide +kernel
def t219022 : CertTree := (.advance 1 4 t225244)
theorem t219022_ok : checkTreeNode 11 72 14 [6,3,10,1,0,4,8,0,5,2] [] [] t219022 = true := by
  dsimp only [t219022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225244_ok]
  decide +kernel
def t219021 : CertTree := (.conflictDup 3 7 7 10)
theorem t219021_ok : checkTreeNode 11 72 14 [5,3,0,1,11,4,6,13,7,2] [] [] t219021 = true := by
  decide +kernel
def t219020 : CertTree := (.conflictDup 0 3 4 7)
theorem t219020_ok : checkTreeNode 11 72 14 [5,3,13,1,11,4,6,0,7,2] [] [] t219020 = true := by
  decide +kernel
def t219019 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219019_ok : checkTreeNode 11 72 14 [5,3,0,1,11,4,6,0,7,2] [13] [] t219019 = true := by
  decide +kernel
def t219018 : CertTree := (.conflictDup 0 4 7 9)
theorem t219018_ok : checkTreeNode 11 72 14 [5,3,11,1,0,4,6,13,7,2] [] [] t219018 = true := by
  decide +kernel
def t219017 : CertTree := (.conflictDup 1 3 3 5)
theorem t219017_ok : checkTreeNode 11 72 14 [5,3,11,1,13,4,6,0,7,2] [] [] t219017 = true := by
  decide +kernel
def t219016 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219016_ok : checkTreeNode 11 72 14 [5,3,11,1,0,4,6,0,7,2] [13] [] t219016 = true := by
  decide +kernel
def t205380 : CertTree := (.branch false t219023 [(2,t219024),(7,t219025)])
theorem t205380_ok : checkTreeNode 11 72 13 [6,3,0,1,10,4,8,0,5,2] [] [] t205380 = true := by
  dsimp only [t205380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219023_ok,t219024_ok,t219025_ok]
  decide +kernel
def t205379 : CertTree := (.advance 1 3 t219022)
theorem t205379_ok : checkTreeNode 11 72 13 [6,3,10,1,0,4,8,0,5,2] [] [] t205379 = true := by
  dsimp only [t205379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219022_ok]
  decide +kernel
def t205378 : CertTree := (.conflictDup 3 6 6 8)
theorem t205378_ok : checkTreeNode 11 72 13 [5,3,0,1,12,4,6,11,7,2] [] [] t205378 = true := by
  decide +kernel
def t205377 : CertTree := (.conflictDup 0 3 7 10)
theorem t205377_ok : checkTreeNode 11 72 13 [5,3,12,1,0,4,6,11,7,2] [] [] t205377 = true := by
  decide +kernel
def t205376 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205376_ok : checkTreeNode 11 72 13 [5,3,0,1,0,4,6,11,7,2] [12] [] t205376 = true := by
  decide +kernel
def t205375 : CertTree := (.branch false t219019 [(2,t219020),(7,t219021)])
theorem t205375_ok : checkTreeNode 11 72 13 [5,3,0,1,11,4,6,0,7,2] [] [] t205375 = true := by
  dsimp only [t205375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219019_ok,t219020_ok,t219021_ok]
  decide +kernel
def t205374 : CertTree := (.branch false t219016 [(4,t219017),(7,t219018)])
theorem t205374_ok : checkTreeNode 11 72 13 [5,3,11,1,0,4,6,0,7,2] [] [] t205374 = true := by
  dsimp only [t205374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219016_ok,t219017_ok,t219018_ok]
  decide +kernel
def t205373 : CertTree := (.conflictDup 3 6 7 10)
theorem t205373_ok : checkTreeNode 11 72 13 [7,3,0,1,4,12,11,9,6,2] [] [] t205373 = true := by
  decide +kernel
def t205372 : CertTree := (.conflictDup 2 5 7 10)
theorem t205372_ok : checkTreeNode 11 72 13 [7,3,12,1,4,0,11,9,6,2] [] [] t205372 = true := by
  decide +kernel
def t205371 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205371_ok : checkTreeNode 11 72 13 [7,3,0,1,4,0,11,9,6,2] [12] [] t205371 = true := by
  decide +kernel
def t205370 : CertTree := (.conflictDup 3 6 7 10)
theorem t205370_ok : checkTreeNode 11 72 13 [6,3,0,1,4,12,11,7,8,2] [] [] t205370 = true := by
  decide +kernel
def t205369 : CertTree := (.conflictDup 2 5 7 10)
theorem t205369_ok : checkTreeNode 11 72 13 [6,3,12,1,4,0,11,7,8,2] [] [] t205369 = true := by
  decide +kernel
def t205368 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205368_ok : checkTreeNode 11 72 13 [6,3,0,1,4,0,11,7,8,2] [12] [] t205368 = true := by
  decide +kernel
def t180385 : CertTree := (.conflictDup 4 6 7 10)
theorem t180385_ok : checkTreeNode 11 72 12 [6,3,0,1,11,4,10,8,5,2] [] [] t180385 = true := by
  decide +kernel
def t180384 : CertTree := (.conflictDup 1 4 7 10)
theorem t180384_ok : checkTreeNode 11 72 12 [6,3,11,1,0,4,10,8,5,2] [] [] t180384 = true := by
  decide +kernel
def t180383 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180383_ok : checkTreeNode 11 72 12 [6,3,0,1,0,4,10,8,5,2] [11] [] t180383 = true := by
  decide +kernel
def t180382 : CertTree := (.conflictDup 4 6 7 9)
theorem t180382_ok : checkTreeNode 11 72 12 [6,3,0,1,11,4,8,10,5,2] [] [] t180382 = true := by
  decide +kernel
def t180381 : CertTree := (.conflictDup 1 4 7 9)
theorem t180381_ok : checkTreeNode 11 72 12 [6,3,11,1,0,4,8,10,5,2] [] [] t180381 = true := by
  decide +kernel
def t180380 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180380_ok : checkTreeNode 11 72 12 [6,3,0,1,0,4,8,10,5,2] [11] [] t180380 = true := by
  decide +kernel
def t180379 : CertTree := (.advance 5 7 t205380)
theorem t180379_ok : checkTreeNode 11 72 12 [6,3,0,1,10,4,8,0,5,2] [] [] t180379 = true := by
  dsimp only [t180379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205380_ok]
  decide +kernel
def t180378 : CertTree := (.advance 5 7 t205379)
theorem t180378_ok : checkTreeNode 11 72 12 [6,3,10,1,0,4,8,0,5,2] [] [] t180378 = true := by
  dsimp only [t180378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205379_ok]
  decide +kernel
def t180377 : CertTree := (.conflictDup 4 6 7 10)
theorem t180377_ok : checkTreeNode 11 72 12 [5,3,0,1,11,4,10,6,7,2] [] [] t180377 = true := by
  decide +kernel
def t180376 : CertTree := (.conflictDup 1 4 7 10)
theorem t180376_ok : checkTreeNode 11 72 12 [5,3,11,1,0,4,10,6,7,2] [] [] t180376 = true := by
  decide +kernel
def t180375 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180375_ok : checkTreeNode 11 72 12 [5,3,0,1,0,4,10,6,7,2] [11] [] t180375 = true := by
  decide +kernel
def t180374 : CertTree := (.branch false t205376 [(2,t205377),(4,t205378)])
theorem t180374_ok : checkTreeNode 11 72 12 [5,3,0,1,0,4,6,11,7,2] [] [] t180374 = true := by
  dsimp only [t180374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205376_ok,t205377_ok,t205378_ok]
  decide +kernel
def t180373 : CertTree := (.advance 3 5 t205375)
theorem t180373_ok : checkTreeNode 11 72 12 [5,3,0,1,11,4,6,0,7,2] [] [] t180373 = true := by
  dsimp only [t180373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205375_ok]
  decide +kernel
def t180372 : CertTree := (.advance 2 4 t205374)
theorem t180372_ok : checkTreeNode 11 72 12 [5,3,11,1,0,4,6,0,7,2] [] [] t180372 = true := by
  dsimp only [t180372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205374_ok]
  decide +kernel
def t180371 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180371_ok : checkTreeNode 11 72 12 [5,3,0,1,0,4,6,0,7,2] [11] [] t180371 = true := by
  decide +kernel
def t180370 : CertTree := (.branch false t205371 [(2,t205372),(5,t205373)])
theorem t180370_ok : checkTreeNode 11 72 12 [7,3,0,1,4,0,11,9,6,2] [] [] t180370 = true := by
  dsimp only [t180370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205371_ok,t205372_ok,t205373_ok]
  decide +kernel
def t180369 : CertTree := (.conflictDup 4 6 7 9)
theorem t180369_ok : checkTreeNode 11 72 12 [7,3,0,1,4,11,0,9,6,2] [] [] t180369 = true := by
  decide +kernel
def t180368 : CertTree := (.conflictDup 1 4 7 9)
theorem t180368_ok : checkTreeNode 11 72 12 [7,3,11,1,4,0,0,9,6,2] [] [] t180368 = true := by
  decide +kernel
def t180367 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t180367_ok : checkTreeNode 11 72 12 [7,3,0,1,4,0,0,9,6,2] [11] [] t180367 = true := by
  decide +kernel
def t180366 : CertTree := (.branch false t205368 [(2,t205369),(5,t205370)])
theorem t180366_ok : checkTreeNode 11 72 12 [6,3,0,1,4,0,11,7,8,2] [] [] t180366 = true := by
  dsimp only [t180366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205368_ok,t205369_ok,t205370_ok]
  decide +kernel
def t180365 : CertTree := (.conflictDup 4 6 7 9)
theorem t180365_ok : checkTreeNode 11 72 12 [6,3,0,1,4,11,0,7,8,2] [] [] t180365 = true := by
  decide +kernel
def t180364 : CertTree := (.conflictDup 1 4 7 9)
theorem t180364_ok : checkTreeNode 11 72 12 [6,3,11,1,4,0,0,7,8,2] [] [] t180364 = true := by
  decide +kernel
def t180363 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t180363_ok : checkTreeNode 11 72 12 [6,3,0,1,4,0,0,7,8,2] [11] [] t180363 = true := by
  decide +kernel
def t146697 : CertTree := (.branch false t180383 [(2,t180384),(4,t180385)])
theorem t146697_ok : checkTreeNode 11 72 11 [6,3,0,1,0,4,10,8,5,2] [] [] t146697 = true := by
  dsimp only [t146697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180383_ok,t180384_ok,t180385_ok]
  decide +kernel
def t146696 : CertTree := (.conflictDup 3 6 7 10)
theorem t146696_ok : checkTreeNode 11 72 11 [6,3,0,1,10,4,0,8,5,2] [] [] t146696 = true := by
  decide +kernel
def t146695 : CertTree := (.conflictDup 1 3 7 9)
theorem t146695_ok : checkTreeNode 11 72 11 [6,3,10,1,0,4,0,8,5,2] [] [] t146695 = true := by
  decide +kernel
def t146694 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146694_ok : checkTreeNode 11 72 11 [6,3,0,1,0,4,0,8,5,2] [10] [] t146694 = true := by
  decide +kernel
def t146693 : CertTree := (.branch false t180380 [(2,t180381),(4,t180382)])
theorem t146693_ok : checkTreeNode 11 72 11 [6,3,0,1,0,4,8,10,5,2] [] [] t146693 = true := by
  dsimp only [t146693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180380_ok,t180381_ok,t180382_ok]
  decide +kernel
def t146692 : CertTree := (.advance 3 5 t180379)
theorem t146692_ok : checkTreeNode 11 72 11 [6,3,0,1,10,4,8,0,5,2] [] [] t146692 = true := by
  dsimp only [t146692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180379_ok]
  decide +kernel
def t146691 : CertTree := (.advance 2 4 t180378)
theorem t146691_ok : checkTreeNode 11 72 11 [6,3,10,1,0,4,8,0,5,2] [] [] t146691 = true := by
  dsimp only [t146691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180378_ok]
  decide +kernel
def t146690 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t146690_ok : checkTreeNode 11 72 11 [6,3,0,1,0,4,8,0,5,2] [10] [] t146690 = true := by
  decide +kernel
def t146689 : CertTree := (.branch false t180375 [(2,t180376),(4,t180377)])
theorem t146689_ok : checkTreeNode 11 72 11 [5,3,0,1,0,4,10,6,7,2] [] [] t146689 = true := by
  dsimp only [t146689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180375_ok,t180376_ok,t180377_ok]
  decide +kernel
def t146688 : CertTree := (.conflictDup 3 6 7 10)
theorem t146688_ok : checkTreeNode 11 72 11 [5,3,0,1,10,4,0,6,7,2] [] [] t146688 = true := by
  decide +kernel
def t146687 : CertTree := (.conflictDup 1 3 7 9)
theorem t146687_ok : checkTreeNode 11 72 11 [5,3,10,1,0,4,0,6,7,2] [] [] t146687 = true := by
  decide +kernel
def t146686 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146686_ok : checkTreeNode 11 72 11 [5,3,0,1,0,4,0,6,7,2] [10] [] t146686 = true := by
  decide +kernel
def t146685 : CertTree := (.branch false t180371 [(2,t180372),(4,t180373),(7,t180374)])
theorem t146685_ok : checkTreeNode 11 72 11 [5,3,0,1,0,4,6,0,7,2] [] [] t146685 = true := by
  dsimp only [t146685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180371_ok,t180372_ok,t180373_ok,t180374_ok]
  decide +kernel
def t146684 : CertTree := (.branch false t180367 [(2,t180368),(5,t180369),(6,t180370)])
theorem t146684_ok : checkTreeNode 11 72 11 [7,3,0,1,4,0,0,9,6,2] [] [] t146684 = true := by
  dsimp only [t146684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180367_ok,t180368_ok,t180369_ok,t180370_ok]
  decide +kernel
def t146683 : CertTree := (.branch false t180363 [(2,t180364),(5,t180365),(6,t180366)])
theorem t146683_ok : checkTreeNode 11 72 11 [6,3,0,1,4,0,0,7,8,2] [] [] t146683 = true := by
  dsimp only [t146683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180363_ok,t180364_ok,t180365_ok,t180366_ok]
  decide +kernel
def t107502 : CertTree := (.branch false t146694 [(2,t146695),(4,t146696),(6,t146697)])
theorem t107502_ok : checkTreeNode 11 72 10 [6,3,0,1,0,4,0,8,5,2] [] [] t107502 = true := by
  dsimp only [t107502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146694_ok,t146695_ok,t146696_ok,t146697_ok]
  decide +kernel
def t107501 : CertTree := (.branch false t146690 [(2,t146691),(4,t146692),(7,t146693)])
theorem t107501_ok : checkTreeNode 11 72 10 [6,3,0,1,0,4,8,0,5,2] [] [] t107501 = true := by
  dsimp only [t107501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146690_ok,t146691_ok,t146692_ok,t146693_ok]
  decide +kernel
def t107500 : CertTree := (.conflictDup 5 7 7 10)
theorem t107500_ok : checkTreeNode 11 72 10 [7,3,0,1,0,4,9,5,6,2] [] [] t107500 = true := by
  decide +kernel
def t107499 : CertTree := (.conflictDup 4 6 7 10)
theorem t107499_ok : checkTreeNode 11 72 10 [7,3,0,1,9,4,0,5,6,2] [] [] t107499 = true := by
  decide +kernel
def t107498 : CertTree := (.conflictDup 1 4 7 10)
theorem t107498_ok : checkTreeNode 11 72 10 [7,3,9,1,0,4,0,5,6,2] [] [] t107498 = true := by
  decide +kernel
def t107497 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107497_ok : checkTreeNode 11 72 10 [7,3,0,1,0,4,0,5,6,2] [9] [] t107497 = true := by
  decide +kernel
def t107496 : CertTree := (.branch false t146686 [(2,t146687),(4,t146688),(6,t146689)])
theorem t107496_ok : checkTreeNode 11 72 10 [5,3,0,1,0,4,0,6,7,2] [] [] t107496 = true := by
  dsimp only [t107496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146686_ok,t146687_ok,t146688_ok,t146689_ok]
  decide +kernel
def t107495 : CertTree := (.conflictDup 5 7 8 10)
theorem t107495_ok : checkTreeNode 11 72 10 [5,3,0,1,0,4,7,6,9,2] [] [] t107495 = true := by
  decide +kernel
def t107494 : CertTree := (.conflictDup 4 6 6 8)
theorem t107494_ok : checkTreeNode 11 72 10 [5,3,0,1,9,4,7,6,0,2] [] [] t107494 = true := by
  decide +kernel
def t107493 : CertTree := (.conflictDup 1 4 6 8)
theorem t107493_ok : checkTreeNode 11 72 10 [5,3,9,1,0,4,7,6,0,2] [] [] t107493 = true := by
  decide +kernel
def t107492 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107492_ok : checkTreeNode 11 72 10 [5,3,0,1,0,4,7,6,0,2] [9] [] t107492 = true := by
  decide +kernel
def t107491 : CertTree := (.advance 5 7 t146685)
theorem t107491_ok : checkTreeNode 11 72 10 [5,3,0,1,0,4,6,0,7,2] [] [] t107491 = true := by
  dsimp only [t107491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146685_ok]
  decide +kernel
def t107490 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107490_ok : checkTreeNode 11 72 10 [5,3,0,1,0,4,6,7,9,2] [] [] t107490 = true := by
  decide +kernel
def t107489 : CertTree := (.conflictDup 4 6 6 8)
theorem t107489_ok : checkTreeNode 11 72 10 [5,3,0,1,9,4,6,7,0,2] [] [] t107489 = true := by
  decide +kernel
def t107488 : CertTree := (.conflictDup 1 4 6 8)
theorem t107488_ok : checkTreeNode 11 72 10 [5,3,9,1,0,4,6,7,0,2] [] [] t107488 = true := by
  decide +kernel
def t107487 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107487_ok : checkTreeNode 11 72 10 [5,3,0,1,0,4,6,7,0,2] [9] [] t107487 = true := by
  decide +kernel
def t107486 : CertTree := (.advance 0 2 t146684)
theorem t107486_ok : checkTreeNode 11 72 10 [7,3,0,1,4,0,0,9,6,2] [] [] t107486 = true := by
  dsimp only [t107486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146684_ok]
  decide +kernel
def t107485 : CertTree := (.dual 8 [(1,p 0x2a520e44731439882c518820c2),(1,p 0x8420318c)] [])
theorem t107485_ok : checkTreeNode 11 72 10 [7,3,0,1,4,0,9,0,6,2] [] [] t107485 = true := by
  decide +kernel
def t107484 : CertTree := (.dual 11 [(1,p 0x2aa90730739439c834618828c2),(3,p 0x2239ce),(1,p 0x4210)] [])
theorem t107484_ok : checkTreeNode 11 72 10 [7,3,0,1,4,9,0,0,6,2] [] [] t107484 = true := by
  decide +kernel
def t107483 : CertTree := (.conflictDup 0 2 2 4)
theorem t107483_ok : checkTreeNode 11 72 10 [7,3,9,1,4,0,0,0,6,2] [] [] t107483 = true := by
  decide +kernel
def t107482 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107482_ok : checkTreeNode 11 72 10 [7,3,0,1,4,0,0,0,6,2] [9] [] t107482 = true := by
  decide +kernel
def t107481 : CertTree := (.advance 8 10 t146683)
theorem t107481_ok : checkTreeNode 11 72 10 [6,3,0,1,4,0,0,7,8,2] [] [] t107481 = true := by
  dsimp only [t107481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146683_ok]
  decide +kernel
def t68049 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t68049_ok : checkTreeNode 11 72 9 [0,3,0,1,0,4,8,6,5,2] [] [] t68049 = true := by
  decide +kernel
def t68048 : CertTree := (.conflictDup 3 6 7 10)
theorem t68048_ok : checkTreeNode 11 72 9 [0,3,0,1,8,4,0,6,5,2] [] [] t68048 = true := by
  decide +kernel
def t68047 : CertTree := (.conflictDup 1 3 7 9)
theorem t68047_ok : checkTreeNode 11 72 9 [0,3,8,1,0,4,0,6,5,2] [] [] t68047 = true := by
  decide +kernel
def t68046 : CertTree := (.conflictDup 0 2 7 9)
theorem t68046_ok : checkTreeNode 11 72 9 [8,3,0,1,0,4,0,6,5,2] [] [] t68046 = true := by
  decide +kernel
def t68045 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68045_ok : checkTreeNode 11 72 9 [0,3,0,1,0,4,0,6,5,2] [8] [] t68045 = true := by
  decide +kernel
def t68044 : CertTree := (.advance 0 2 t107502)
theorem t68044_ok : checkTreeNode 11 72 9 [6,3,0,1,0,4,0,8,5,2] [] [] t68044 = true := by
  dsimp only [t68044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107502_ok]
  decide +kernel
def t68043 : CertTree := (.advance 0 2 t107501)
theorem t68043_ok : checkTreeNode 11 72 9 [6,3,0,1,0,4,8,0,5,2] [] [] t68043 = true := by
  dsimp only [t68043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107501_ok]
  decide +kernel
def t68042 : CertTree := (.conflictDup 0 2 3 5)
theorem t68042_ok : checkTreeNode 11 72 9 [6,3,0,1,8,4,0,0,5,2] [] [] t68042 = true := by
  decide +kernel
def t68041 : CertTree := (.conflictDup 0 2 2 4)
theorem t68041_ok : checkTreeNode 11 72 9 [6,3,8,1,0,4,0,0,5,2] [] [] t68041 = true := by
  decide +kernel
def t68040 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68040_ok : checkTreeNode 11 72 9 [6,3,0,1,0,4,0,0,5,2] [8] [] t68040 = true := by
  decide +kernel
def t68039 : CertTree := (.branch false t107497 [(2,t107498),(4,t107499),(6,t107500)])
theorem t68039_ok : checkTreeNode 11 72 9 [7,3,0,1,0,4,0,5,6,2] [] [] t68039 = true := by
  dsimp only [t68039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107497_ok,t107498_ok,t107499_ok,t107500_ok]
  decide +kernel
def t68038 : CertTree := (.advance 8 10 t107496)
theorem t68038_ok : checkTreeNode 11 72 9 [5,3,0,1,0,4,0,6,7,2] [] [] t68038 = true := by
  dsimp only [t68038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107496_ok]
  decide +kernel
def t68037 : CertTree := (.branch false t107492 [(2,t107493),(4,t107494),(8,t107495)])
theorem t68037_ok : checkTreeNode 11 72 9 [5,3,0,1,0,4,7,6,0,2] [] [] t68037 = true := by
  dsimp only [t68037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107492_ok,t107493_ok,t107494_ok,t107495_ok]
  decide +kernel
def t68036 : CertTree := (.advance 8 10 t107491)
theorem t68036_ok : checkTreeNode 11 72 9 [5,3,0,1,0,4,6,0,7,2] [] [] t68036 = true := by
  dsimp only [t68036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107491_ok]
  decide +kernel
def t68035 : CertTree := (.branch false t107487 [(2,t107488),(4,t107489),(8,t107490)])
theorem t68035_ok : checkTreeNode 11 72 9 [5,3,0,1,0,4,6,7,0,2] [] [] t68035 = true := by
  dsimp only [t68035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107487_ok,t107488_ok,t107489_ok,t107490_ok]
  decide +kernel
def t68034 : CertTree := (.branch false t107482 [(2,t107483),(5,t107484),(6,t107485),(7,t107486)])
theorem t68034_ok : checkTreeNode 11 72 9 [7,3,0,1,4,0,0,0,6,2] [] [] t68034 = true := by
  dsimp only [t68034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107482_ok,t107483_ok,t107484_ok,t107485_ok,t107486_ok]
  decide +kernel
def t68033 : CertTree := (.advance 0 2 t107481)
theorem t68033_ok : checkTreeNode 11 72 9 [6,3,0,1,4,0,0,7,8,2] [] [] t68033 = true := by
  dsimp only [t68033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107481_ok]
  decide +kernel
def t68032 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68032_ok : checkTreeNode 11 72 9 [6,3,0,1,4,0,8,7,0,2] [] [] t68032 = true := by
  decide +kernel
def t68031 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t68031_ok : checkTreeNode 11 72 9 [6,3,0,1,4,8,0,7,0,2] [] [] t68031 = true := by
  decide +kernel
def t68030 : CertTree := (.conflictDup 0 2 2 4)
theorem t68030_ok : checkTreeNode 11 72 9 [6,3,8,1,4,0,0,7,0,2] [] [] t68030 = true := by
  decide +kernel
def t68029 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68029_ok : checkTreeNode 11 72 9 [6,3,0,1,4,0,0,7,0,2] [8] [] t68029 = true := by
  decide +kernel
def t36440 : CertTree := (.branch false t68045 [(0,t68046),(2,t68047),(4,t68048),(6,t68049)])
theorem t36440_ok : checkTreeNode 11 72 8 [0,3,0,1,0,4,0,6,5,2] [] [] t36440 = true := by
  dsimp only [t36440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68045_ok,t68046_ok,t68047_ok,t68048_ok,t68049_ok]
  decide +kernel
def t36439 : CertTree := (.branch false t68040 [(2,t68041),(4,t68042),(6,t68043),(7,t68044)])
theorem t36439_ok : checkTreeNode 11 72 8 [6,3,0,1,0,4,0,0,5,2] [] [] t36439 = true := by
  dsimp only [t36439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68040_ok,t68041_ok,t68042_ok,t68043_ok,t68044_ok]
  decide +kernel
def t36438 : CertTree := (.conflictDup 5 7 7 9)
theorem t36438_ok : checkTreeNode 11 72 8 [0,3,0,1,0,4,7,5,6,2] [] [] t36438 = true := by
  decide +kernel
def t36437 : CertTree := (.conflictDup 3 5 8 10)
theorem t36437_ok : checkTreeNode 11 72 8 [0,3,0,1,7,4,0,5,6,2] [] [] t36437 = true := by
  decide +kernel
def t36436 : CertTree := (.conflictDup 2 4 8 10)
theorem t36436_ok : checkTreeNode 11 72 8 [0,3,7,1,0,4,0,5,6,2] [] [] t36436 = true := by
  decide +kernel
def t36435 : CertTree := (.advance 8 10 t68039)
theorem t36435_ok : checkTreeNode 11 72 8 [7,3,0,1,0,4,0,5,6,2] [] [] t36435 = true := by
  dsimp only [t36435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68039_ok]
  decide +kernel
def t36434 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36434_ok : checkTreeNode 11 72 8 [0,3,0,1,0,4,0,5,6,2] [7] [] t36434 = true := by
  decide +kernel
def t36433 : CertTree := (.conflictDup 0 2 8 10)
theorem t36433_ok : checkTreeNode 11 72 8 [6,3,0,1,0,4,0,5,7,2] [] [] t36433 = true := by
  decide +kernel
def t36432 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t36432_ok : checkTreeNode 11 72 8 [6,3,0,1,0,4,7,5,0,2] [] [] t36432 = true := by
  decide +kernel
def t36431 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t36431_ok : checkTreeNode 11 72 8 [6,3,0,1,7,4,0,5,0,2] [] [] t36431 = true := by
  decide +kernel
def t36430 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36430_ok : checkTreeNode 11 72 8 [6,3,7,1,0,4,0,5,0,2] [] [] t36430 = true := by
  decide +kernel
def t36429 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36429_ok : checkTreeNode 11 72 8 [6,3,0,1,0,4,0,5,0,2] [7] [] t36429 = true := by
  decide +kernel
def t36428 : CertTree := (.advance 0 2 t68038)
theorem t36428_ok : checkTreeNode 11 72 8 [5,3,0,1,0,4,0,6,7,2] [] [] t36428 = true := by
  dsimp only [t36428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68038_ok]
  decide +kernel
def t36427 : CertTree := (.advance 0 2 t68037)
theorem t36427_ok : checkTreeNode 11 72 8 [5,3,0,1,0,4,7,6,0,2] [] [] t36427 = true := by
  dsimp only [t36427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68037_ok]
  decide +kernel
def t36426 : CertTree := (.conflictDup 0 2 3 5)
theorem t36426_ok : checkTreeNode 11 72 8 [5,3,0,1,7,4,0,6,0,2] [] [] t36426 = true := by
  decide +kernel
def t36425 : CertTree := (.conflictDup 0 2 2 4)
theorem t36425_ok : checkTreeNode 11 72 8 [5,3,7,1,0,4,0,6,0,2] [] [] t36425 = true := by
  decide +kernel
def t36424 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36424_ok : checkTreeNode 11 72 8 [5,3,0,1,0,4,0,6,0,2] [7] [] t36424 = true := by
  decide +kernel
def t36423 : CertTree := (.advance 0 2 t68036)
theorem t36423_ok : checkTreeNode 11 72 8 [5,3,0,1,0,4,6,0,7,2] [] [] t36423 = true := by
  dsimp only [t36423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68036_ok]
  decide +kernel
def t36422 : CertTree := (.advance 0 2 t68035)
theorem t36422_ok : checkTreeNode 11 72 8 [5,3,0,1,0,4,6,7,0,2] [] [] t36422 = true := by
  dsimp only [t36422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68035_ok]
  decide +kernel
def t36421 : CertTree := (.conflictDup 0 2 3 5)
theorem t36421_ok : checkTreeNode 11 72 8 [5,3,0,1,7,4,6,0,0,2] [] [] t36421 = true := by
  decide +kernel
def t36420 : CertTree := (.conflictDup 1 3 5 7)
theorem t36420_ok : checkTreeNode 11 72 8 [5,3,7,1,0,4,6,0,0,2] [] [] t36420 = true := by
  decide +kernel
def t36419 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t36419_ok : checkTreeNode 11 72 8 [5,3,0,1,0,4,6,0,0,2] [7] [] t36419 = true := by
  decide +kernel
def t36418 : CertTree := (.dual 50 [(2,p 0x2aa92628931068c310b),(1,p 0x2a88e628731068a310b),(2,p 0x2a78e628731058a310b),(25,p 0x3)] [])
theorem t36418_ok : checkTreeNode 11 72 8 [0,3,0,1,4,0,0,7,6,2] [] [] t36418 = true := by
  decide +kernel
def t36417 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t36417_ok : checkTreeNode 11 72 8 [0,3,0,1,4,0,7,0,6,2] [] [] t36417 = true := by
  decide +kernel
def t36416 : CertTree := (.dual 4999 [(441,p 0x55528e610728739068a310b),(147,p 0x54739c4883105),(74,p 0x128403),(2426,p 0x3)] [])
theorem t36416_ok : checkTreeNode 11 72 8 [0,3,0,1,4,7,0,0,6,2] [] [] t36416 = true := by
  decide +kernel
def t36415 : CertTree := (.conflictDup 2 4 8 10)
theorem t36415_ok : checkTreeNode 11 72 8 [0,3,7,1,4,0,0,0,6,2] [] [] t36415 = true := by
  decide +kernel
def t36414 : CertTree := (.advance 8 10 t68034)
theorem t36414_ok : checkTreeNode 11 72 8 [7,3,0,1,4,0,0,0,6,2] [] [] t36414 = true := by
  dsimp only [t36414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68034_ok]
  decide +kernel
def t36413 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t36413_ok : checkTreeNode 11 72 8 [0,3,0,1,4,0,0,0,6,2] [7] [] t36413 = true := by
  decide +kernel
def t36412 : CertTree := (.conflictDup 0 2 8 10)
theorem t36412_ok : checkTreeNode 11 72 8 [6,3,0,1,4,0,0,0,7,2] [] [] t36412 = true := by
  decide +kernel
def t36411 : CertTree := (.branch false t68029 [(2,t68030),(5,t68031),(6,t68032),(8,t68033)])
theorem t36411_ok : checkTreeNode 11 72 8 [6,3,0,1,4,0,0,7,0,2] [] [] t36411 = true := by
  dsimp only [t36411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68029_ok,t68030_ok,t68031_ok,t68032_ok,t68033_ok]
  decide +kernel
def t36410 : CertTree := (.dual 10000 [(270,p 0xaaa520e4c8314418834518828c2),(811,p 0xaaa520e44731439882c518828c2),(1351,p 0x548420318c),(271,p 0x2a4210)] [])
theorem t36410_ok : checkTreeNode 11 72 8 [6,3,0,1,4,0,7,0,0,2] [] [] t36410 = true := by
  decide +kernel
def t36409 : CertTree := (.dual 10000 [(769,p 0xaaaa90730839441c834618830c2),(385,p 0x1544739c20c6),(1923,p 0xaa239ce),(385,p 0x2a4210)] [])
theorem t36409_ok : checkTreeNode 11 72 8 [6,3,0,1,4,7,0,0,0,2] [] [] t36409 = true := by
  decide +kernel
def t36408 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t36408_ok : checkTreeNode 11 72 8 [6,3,7,1,4,0,0,0,0,2] [] [] t36408 = true := by
  decide +kernel
def t36407 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t36407_ok : checkTreeNode 11 72 8 [6,3,0,1,4,0,0,0,0,2] [7] [] t36407 = true := by
  decide +kernel
def t16878 : CertTree := (.advance 8 10 t36440)
theorem t16878_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,0,6,5,2] [] [] t16878 = true := by
  dsimp only [t16878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36440_ok]
  decide +kernel
def t16877 : CertTree := (.dual 10000 [(1111,p 0x54a41c520c3c729068a3109),(5556,p 0x3)] [])
theorem t16877_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,6,0,5,2] [] [] t16877 = true := by
  decide +kernel
def t16876 : CertTree := (.conflictDup 3 5 8 10)
theorem t16876_ok : checkTreeNode 11 72 7 [0,3,0,1,6,4,0,0,5,2] [] [] t16876 = true := by
  decide +kernel
def t16875 : CertTree := (.conflictDup 2 4 8 10)
theorem t16875_ok : checkTreeNode 11 72 7 [0,3,6,1,0,4,0,0,5,2] [] [] t16875 = true := by
  decide +kernel
def t16874 : CertTree := (.advance 8 10 t36439)
theorem t16874_ok : checkTreeNode 11 72 7 [6,3,0,1,0,4,0,0,5,2] [] [] t16874 = true := by
  dsimp only [t16874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36439_ok]
  decide +kernel
def t16873 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16873_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,0,0,5,2] [6] [] t16873 = true := by
  decide +kernel
def t16872 : CertTree := (.branch false t36434 [(0,t36435),(2,t36436),(4,t36437),(6,t36438)])
theorem t16872_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,0,5,6,2] [] [] t16872 = true := by
  dsimp only [t16872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36434_ok,t36435_ok,t36436_ok,t36437_ok,t36438_ok]
  decide +kernel
def t16871 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16871_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,6,5,0,2] [] [] t16871 = true := by
  decide +kernel
def t16870 : CertTree := (.dual 10 [(1,p 0xa94941520e610728839068a310b),(4,p 0x129483)] [])
theorem t16870_ok : checkTreeNode 11 72 7 [0,3,0,1,6,4,0,5,0,2] [] [] t16870 = true := by
  decide +kernel
def t16869 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16869_ok : checkTreeNode 11 72 7 [0,3,6,1,0,4,0,5,0,2] [] [] t16869 = true := by
  decide +kernel
def t16868 : CertTree := (.branch false t36429 [(2,t36430),(4,t36431),(6,t36432),(8,t36433)])
theorem t16868_ok : checkTreeNode 11 72 7 [6,3,0,1,0,4,0,5,0,2] [] [] t16868 = true := by
  dsimp only [t16868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36429_ok,t36430_ok,t36431_ok,t36432_ok,t36433_ok]
  decide +kernel
def t16867 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16867_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,0,5,0,2] [6] [] t16867 = true := by
  decide +kernel
def t16866 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c729068a3109)] [])
theorem t16866_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,5,0,6,2] [] [] t16866 = true := by
  decide +kernel
def t16865 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16865_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,5,6,0,2] [] [] t16865 = true := by
  decide +kernel
def t16864 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t16864_ok : checkTreeNode 11 72 7 [0,3,0,1,6,4,5,0,0,2] [] [] t16864 = true := by
  decide +kernel
def t16863 : CertTree := (.conflictDup 1 3 5 7)
theorem t16863_ok : checkTreeNode 11 72 7 [0,3,6,1,0,4,5,0,0,2] [] [] t16863 = true := by
  decide +kernel
def t16862 : CertTree := (.conflictDup 0 2 5 7)
theorem t16862_ok : checkTreeNode 11 72 7 [6,3,0,1,0,4,5,0,0,2] [] [] t16862 = true := by
  decide +kernel
def t16861 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t16861_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,5,0,0,2] [6] [] t16861 = true := by
  decide +kernel
def t16860 : CertTree := (.conflictDup 0 2 8 10)
theorem t16860_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,0,0,6,2] [] [] t16860 = true := by
  decide +kernel
def t16859 : CertTree := (.branch false t36424 [(2,t36425),(4,t36426),(6,t36427),(8,t36428)])
theorem t16859_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,0,6,0,2] [] [] t16859 = true := by
  dsimp only [t16859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36424_ok,t36425_ok,t36426_ok,t36427_ok,t36428_ok]
  decide +kernel
def t16858 : CertTree := (.branch false t36419 [(2,t36420),(4,t36421),(7,t36422),(8,t36423)])
theorem t16858_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,6,0,0,2] [] [] t16858 = true := by
  dsimp only [t16858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36419_ok,t36420_ok,t36421_ok,t36422_ok,t36423_ok]
  decide +kernel
def t16857 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x2a4210)] [])
theorem t16857_ok : checkTreeNode 11 72 7 [5,3,0,1,6,4,0,0,0,2] [] [] t16857 = true := by
  decide +kernel
def t16856 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t16856_ok : checkTreeNode 11 72 7 [5,3,6,1,0,4,0,0,0,2] [] [] t16856 = true := by
  decide +kernel
def t16855 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16855_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,0,0,0,2] [6] [] t16855 = true := by
  decide +kernel
def t16854 : CertTree := (.branch false t36413 [(0,t36414),(2,t36415),(5,t36416),(6,t36417),(7,t36418)])
theorem t16854_ok : checkTreeNode 11 72 7 [0,3,0,1,4,0,0,0,6,2] [] [] t16854 = true := by
  dsimp only [t16854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36413_ok,t36414_ok,t36415_ok,t36416_ok,t36417_ok,t36418_ok]
  decide +kernel
def t16853 : CertTree := (.dual 10 [(1,p 0x1529282a890628831068a310b),(4,p 0x129483)] [])
theorem t16853_ok : checkTreeNode 11 72 7 [0,3,0,1,4,0,0,6,0,2] [] [] t16853 = true := by
  decide +kernel
def t16852 : CertTree := (.dual 10004 [(581,p 0x1554a41ca90628731068a310b),(466,p 0x1554a41c88e628731058a310b),(348,p 0x1521080c6305),(582,p 0xa908405),(349,p 0x149485)] [])
theorem t16852_ok : checkTreeNode 11 72 7 [0,3,0,1,4,0,6,0,0,2] [] [] t16852 = true := by
  decide +kernel
def t16851 : CertTree := (.dual 10002 [(370,p 0x1555524e610728839068c310d),(618,p 0x1555520e60e728739058a310b),(308,p 0x2a98e7385),(679,p 0x2a88e7385),(62,p 0xa908405),(617,p 0x9908405),(679,p 0x129485)] [])
theorem t16851_ok : checkTreeNode 11 72 7 [0,3,0,1,4,6,0,0,0,2] [] [] t16851 = true := by
  decide +kernel
def t16850 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t16850_ok : checkTreeNode 11 72 7 [0,3,6,1,4,0,0,0,0,2] [] [] t16850 = true := by
  decide +kernel
def t16849 : CertTree := (.branch false t36407 [(2,t36408),(5,t36409),(6,t36410),(7,t36411),(8,t36412)])
theorem t16849_ok : checkTreeNode 11 72 7 [6,3,0,1,4,0,0,0,0,2] [] [] t16849 = true := by
  dsimp only [t16849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36407_ok,t36408_ok,t36409_ok,t36410_ok,t36411_ok,t36412_ok]
  decide +kernel
def t16848 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t16848_ok : checkTreeNode 11 72 7 [0,3,0,1,4,0,0,0,0,2] [6] [] t16848 = true := by
  decide +kernel
def t5958 : CertTree := (.branch false t16873 [(0,t16874),(2,t16875),(4,t16876),(6,t16877),(7,t16878)])
theorem t5958_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,0,0,5,2] [] [] t5958 = true := by
  dsimp only [t5958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16873_ok,t16874_ok,t16875_ok,t16876_ok,t16877_ok,t16878_ok]
  decide +kernel
def t5957 : CertTree := (.branch false t16867 [(0,t16868),(2,t16869),(4,t16870),(6,t16871),(8,t16872)])
theorem t5957_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,0,5,0,2] [] [] t5957 = true := by
  dsimp only [t5957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16867_ok,t16868_ok,t16869_ok,t16870_ok,t16871_ok,t16872_ok]
  decide +kernel
def t5956 : CertTree := (.branch false t16861 [(0,t16862),(2,t16863),(4,t16864),(7,t16865),(8,t16866)])
theorem t5956_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,5,0,0,2] [] [] t5956 = true := by
  dsimp only [t5956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16861_ok,t16862_ok,t16863_ok,t16864_ok,t16865_ok,t16866_ok]
  decide +kernel
def t5955 : CertTree := (.dual 10002 [(370,p 0x1555524e610728839068c310d),(618,p 0x1555520e60e728739058a310b),(308,p 0x2a98e7385),(679,p 0x2a88e7385),(62,p 0xa908405),(617,p 0x9908405),(679,p 0x129485)] [])
theorem t5955_ok : checkTreeNode 11 72 6 [0,3,0,1,5,4,0,0,0,2] [] [] t5955 = true := by
  decide +kernel
def t5954 : CertTree := (.dual 9999 [(833,p 0x1555524e61e314818a30a5109),(417,p 0xaaa990730d18a40c5189),(208,p 0xaaa88e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5954_ok : checkTreeNode 11 72 6 [0,3,5,1,0,4,0,0,0,2] [] [] t5954 = true := by
  decide +kernel
def t5953 : CertTree := (.branch false t16855 [(2,t16856),(4,t16857),(6,t16858),(7,t16859),(8,t16860)])
theorem t5953_ok : checkTreeNode 11 72 6 [5,3,0,1,0,4,0,0,0,2] [] [] t5953 = true := by
  dsimp only [t5953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16855_ok,t16856_ok,t16857_ok,t16858_ok,t16859_ok,t16860_ok]
  decide +kernel
def t5952 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5952_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,0,0,0,2] [5] [] t5952 = true := by
  decide +kernel
def t5951 : CertTree := (.branch false t16848 [(0,t16849),(2,t16850),(5,t16851),(6,t16852),(7,t16853),(8,t16854)])
theorem t5951_ok : checkTreeNode 11 72 6 [0,3,0,1,4,0,0,0,0,2] [] [] t5951 = true := by
  dsimp only [t5951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16848_ok,t16849_ok,t16850_ok,t16851_ok,t16852_ok,t16853_ok,t16854_ok]
  decide +kernel
def t1646 : CertTree := (.branch false t5952 [(0,t5953),(2,t5954),(4,t5955),(6,t5956),(7,t5957),(8,t5958)])
theorem t1646_ok : checkTreeNode 11 72 5 [0,3,0,1,0,4,0,0,0,2] [] [] t1646 = true := by
  dsimp only [t1646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5952_ok,t5953_ok,t5954_ok,t5955_ok,t5956_ok,t5957_ok,t5958_ok]
  decide +kernel
def t1645 : CertTree := (.advance 3 5 t5951)
theorem t1645_ok : checkTreeNode 11 72 5 [0,3,0,1,4,0,0,0,0,2] [] [] t1645 = true := by
  dsimp only [t1645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5951_ok]
  decide +kernel
end Pure11L72
