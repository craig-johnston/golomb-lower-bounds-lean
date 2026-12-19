import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t192346 : CertTree := (.conflictDup 3 6 7 10)
theorem t192346_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,11,10,9,6,2] [] [] t192346 = true := by
  decide +kernel
def t192345 : CertTree := (.conflictDup 0 3 8 11)
theorem t192345_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,11,10,9,6,2] [] [] t192345 = true := by
  decide +kernel
def t192344 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192344_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,11,10,9,6,2] [13] [] t192344 = true := by
  decide +kernel
def t192343 : CertTree := (.conflictDup 3 6 6 8)
theorem t192343_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,13,10,9,6,2] [] [] t192343 = true := by
  decide +kernel
def t192342 : CertTree := (.conflictDup 0 3 8 11)
theorem t192342_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,0,10,9,6,2] [] [] t192342 = true := by
  decide +kernel
def t192341 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192341_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,0,10,9,6,2] [13] [] t192341 = true := by
  decide +kernel
def t192340 : CertTree := (.conflictDup 4 6 7 9)
theorem t192340_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,10,11,9,6,2] [] [] t192340 = true := by
  decide +kernel
def t192339 : CertTree := (.conflictDup 0 3 8 11)
theorem t192339_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,10,11,9,6,2] [] [] t192339 = true := by
  decide +kernel
def t192338 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192338_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,10,11,9,6,2] [13] [] t192338 = true := by
  decide +kernel
def t192337 : CertTree := (.conflictDup 4 7 7 10)
theorem t192337_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,10,13,9,6,2] [] [] t192337 = true := by
  decide +kernel
def t192336 : CertTree := (.conflictDup 0 3 8 11)
theorem t192336_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,10,0,9,6,2] [] [] t192336 = true := by
  decide +kernel
def t192335 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192335_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,10,0,9,6,2] [13] [] t192335 = true := by
  decide +kernel
def t192334 : CertTree := (.conflictDup 3 6 7 10)
theorem t192334_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,11,9,10,6,2] [] [] t192334 = true := by
  decide +kernel
def t192333 : CertTree := (.conflictDup 2 4 8 11)
theorem t192333_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,11,9,10,6,2] [] [] t192333 = true := by
  decide +kernel
def t192332 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192332_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,11,9,10,6,2] [13] [] t192332 = true := by
  decide +kernel
def t192331 : CertTree := (.conflictDup 5 7 8 11)
theorem t192331_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,10,9,13,6,2] [] [] t192331 = true := by
  decide +kernel
def t192330 : CertTree := (.conflictDup 1 4 5 7)
theorem t192330_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,10,9,0,6,2] [] [] t192330 = true := by
  decide +kernel
def t192329 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192329_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,10,9,0,6,2] [13] [] t192329 = true := by
  decide +kernel
def t192328 : CertTree := (.conflictDup 5 7 8 11)
theorem t192328_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,11,9,13,6,2] [] [] t192328 = true := by
  decide +kernel
def t192327 : CertTree := (.conflictDup 1 4 5 7)
theorem t192327_ok : checkTreeNode 12 85 14 [1,3,13,5,7,10,11,9,0,6,2] [] [] t192327 = true := by
  decide +kernel
def t192326 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192326_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,11,9,0,6,2] [13] [] t192326 = true := by
  decide +kernel
def t192325 : CertTree := (.conflictDup 4 7 7 11)
theorem t192325_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,9,11,10,6,2] [] [] t192325 = true := by
  decide +kernel
def t192324 : CertTree := (.conflictDup 2 4 8 11)
theorem t192324_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,9,11,10,6,2] [] [] t192324 = true := by
  decide +kernel
def t192323 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192323_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,9,11,10,6,2] [13] [] t192323 = true := by
  decide +kernel
def t192322 : CertTree := (.conflictDup 6 8 8 10)
theorem t192322_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,10,13,6,2] [] [] t192322 = true := by
  decide +kernel
def t192321 : CertTree := (.conflictDup 2 4 4 6)
theorem t192321_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,9,10,0,6,2] [] [] t192321 = true := by
  decide +kernel
def t192320 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192320_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,10,0,6,2] [13] [] t192320 = true := by
  decide +kernel
def t192319 : CertTree := (.conflictDup 5 7 8 10)
theorem t192319_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,9,11,13,6,2] [] [] t192319 = true := by
  decide +kernel
def t192318 : CertTree := (.conflictDup 0 3 4 6)
theorem t192318_ok : checkTreeNode 12 85 14 [1,3,13,5,7,10,9,11,0,6,2] [] [] t192318 = true := by
  decide +kernel
def t192317 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192317_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,9,11,0,6,2] [13] [] t192317 = true := by
  decide +kernel
def t168694 : CertTree := (.conflictDup 5 7 8 11)
theorem t168694_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,7,9,11,6,2] [] [] t168694 = true := by
  decide +kernel
def t168693 : CertTree := (.conflictDup 2 4 8 10)
theorem t168693_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,7,9,11,6,2] [] [] t168693 = true := by
  decide +kernel
def t168692 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168692_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,7,9,11,6,2] [12] [] t168692 = true := by
  decide +kernel
def t168691 : CertTree := (.conflictDup 5 7 8 10)
theorem t168691_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,7,9,12,6,2] [] [] t168691 = true := by
  decide +kernel
def t168690 : CertTree := (.conflictDup 0 3 6 8)
theorem t168690_ok : checkTreeNode 12 85 13 [1,3,12,5,10,11,7,9,0,6,2] [] [] t168690 = true := by
  decide +kernel
def t168689 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168689_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,7,9,0,6,2] [12] [] t168689 = true := by
  decide +kernel
def t168688 : CertTree := (.conflictDup 6 8 8 10)
theorem t168688_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,7,11,12,6,2] [] [] t168688 = true := by
  decide +kernel
def t168687 : CertTree := (.conflictDup 2 5 5 8)
theorem t168687_ok : checkTreeNode 12 85 13 [1,3,12,5,10,9,7,11,0,6,2] [] [] t168687 = true := by
  decide +kernel
def t168686 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168686_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,7,11,0,6,2] [12] [] t168686 = true := by
  decide +kernel
def t168685 : CertTree := (.conflictDup 4 6 8 11)
theorem t168685_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,7,10,12,6,2] [] [] t168685 = true := by
  decide +kernel
def t168684 : CertTree := (.conflictDup 2 4 6 8)
theorem t168684_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,7,10,0,6,2] [] [] t168684 = true := by
  decide +kernel
def t168683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168683_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,7,10,0,6,2] [12] [] t168683 = true := by
  decide +kernel
def t168682 : CertTree := (.conflictDup 6 8 8 10)
theorem t168682_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,7,11,12,6,2] [] [] t168682 = true := by
  decide +kernel
def t168681 : CertTree := (.conflictDup 2 4 5 7)
theorem t168681_ok : checkTreeNode 12 85 13 [1,3,12,5,9,10,7,11,0,6,2] [] [] t168681 = true := by
  decide +kernel
def t168680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168680_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,7,11,0,6,2] [12] [] t168680 = true := by
  decide +kernel
def t168679 : CertTree := (.conflictDup 3 5 8 11)
theorem t168679_ok : checkTreeNode 12 85 13 [1,3,0,5,12,7,11,10,9,6,2] [] [] t168679 = true := by
  decide +kernel
def t168678 : CertTree := (.conflictDup 2 4 8 11)
theorem t168678_ok : checkTreeNode 12 85 13 [1,3,12,5,0,7,11,10,9,6,2] [] [] t168678 = true := by
  decide +kernel
def t168677 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168677_ok : checkTreeNode 12 85 13 [1,3,0,5,0,7,11,10,9,6,2] [12] [] t168677 = true := by
  decide +kernel
def t168676 : CertTree := (.conflictDup 5 7 7 9)
theorem t168676_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,12,10,9,6,2] [] [] t168676 = true := by
  decide +kernel
def t168675 : CertTree := (.conflictDup 2 4 8 11)
theorem t168675_ok : checkTreeNode 12 85 13 [1,3,12,5,11,7,0,10,9,6,2] [] [] t168675 = true := by
  decide +kernel
def t168674 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168674_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,0,10,9,6,2] [12] [] t168674 = true := by
  decide +kernel
def t168673 : CertTree := (.conflictDup 4 6 8 10)
theorem t168673_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,10,9,12,6,2] [] [] t168673 = true := by
  decide +kernel
def t168672 : CertTree := (.conflictDup 2 4 5 7)
theorem t168672_ok : checkTreeNode 12 85 13 [1,3,12,5,11,7,10,9,0,6,2] [] [] t168672 = true := by
  decide +kernel
def t168671 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168671_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,10,9,0,6,2] [12] [] t168671 = true := by
  decide +kernel
def t168670 : CertTree := (.conflictDup 6 8 8 11)
theorem t168670_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,11,9,12,6,2] [] [] t168670 = true := by
  decide +kernel
def t168669 : CertTree := (.conflictDup 1 4 6 8)
theorem t168669_ok : checkTreeNode 12 85 13 [1,3,12,5,10,7,11,9,0,6,2] [] [] t168669 = true := by
  decide +kernel
def t168668 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168668_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,11,9,0,6,2] [12] [] t168668 = true := by
  decide +kernel
def t168667 : CertTree := (.conflictDup 6 8 8 11)
theorem t168667_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,9,11,12,6,2] [] [] t168667 = true := by
  decide +kernel
def t168666 : CertTree := (.conflictDup 1 4 6 8)
theorem t168666_ok : checkTreeNode 12 85 13 [1,3,12,5,10,7,9,11,0,6,2] [] [] t168666 = true := by
  decide +kernel
def t168665 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168665_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,9,11,0,6,2] [12] [] t168665 = true := by
  decide +kernel
def t168664 : CertTree := (.branch false t192344 [(2,t192345),(5,t192346)])
theorem t168664_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,11,10,9,6,2] [] [] t168664 = true := by
  dsimp only [t168664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192344_ok,t192345_ok,t192346_ok]
  decide +kernel
def t168663 : CertTree := (.branch false t192341 [(2,t192342),(6,t192343)])
theorem t168663_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,0,10,9,6,2] [] [] t168663 = true := by
  dsimp only [t168663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192341_ok,t192342_ok,t192343_ok]
  decide +kernel
def t168662 : CertTree := (.branch false t192338 [(2,t192339),(5,t192340)])
theorem t168662_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,10,11,9,6,2] [] [] t168662 = true := by
  dsimp only [t168662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192338_ok,t192339_ok,t192340_ok]
  decide +kernel
def t168661 : CertTree := (.branch false t192335 [(2,t192336),(7,t192337)])
theorem t168661_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,10,0,9,6,2] [] [] t168661 = true := by
  dsimp only [t168661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192335_ok,t192336_ok,t192337_ok]
  decide +kernel
def t168660 : CertTree := (.branch false t192332 [(2,t192333),(5,t192334)])
theorem t168660_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,11,9,10,6,2] [] [] t168660 = true := by
  dsimp only [t168660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192332_ok,t192333_ok,t192334_ok]
  decide +kernel
def t168659 : CertTree := (.branch false t192329 [(2,t192330),(8,t192331)])
theorem t168659_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,10,9,0,6,2] [] [] t168659 = true := by
  dsimp only [t168659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192329_ok,t192330_ok,t192331_ok]
  decide +kernel
def t168658 : CertTree := (.branch false t192326 [(2,t192327),(8,t192328)])
theorem t168658_ok : checkTreeNode 12 85 13 [1,3,0,5,7,10,11,9,0,6,2] [] [] t168658 = true := by
  dsimp only [t168658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192326_ok,t192327_ok,t192328_ok]
  decide +kernel
def t168657 : CertTree := (.branch false t192323 [(2,t192324),(5,t192325)])
theorem t168657_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,9,11,10,6,2] [] [] t168657 = true := by
  dsimp only [t168657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192323_ok,t192324_ok,t192325_ok]
  decide +kernel
def t168656 : CertTree := (.branch false t192320 [(2,t192321),(8,t192322)])
theorem t168656_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,9,10,0,6,2] [] [] t168656 = true := by
  dsimp only [t168656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192320_ok,t192321_ok,t192322_ok]
  decide +kernel
def t168655 : CertTree := (.branch false t192317 [(2,t192318),(8,t192319)])
theorem t168655_ok : checkTreeNode 12 85 13 [1,3,0,5,7,10,9,11,0,6,2] [] [] t168655 = true := by
  dsimp only [t168655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192317_ok,t192318_ok,t192319_ok]
  decide +kernel
def t168622 : CertTree := (.conflictDup 4 6 8 11)
theorem t168622_ok : checkTreeNode 12 85 13 [1,3,0,5,11,10,8,6,12,7,2] [] [] t168622 = true := by
  decide +kernel
def t168621 : CertTree := (.conflictDup 0 4 4 6)
theorem t168621_ok : checkTreeNode 12 85 13 [1,3,12,5,11,10,8,6,0,7,2] [] [] t168621 = true := by
  decide +kernel
def t168620 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168620_ok : checkTreeNode 12 85 13 [1,3,0,5,11,10,8,6,0,7,2] [12] [] t168620 = true := by
  decide +kernel
def t168619 : CertTree := (.conflictDup 5 7 8 11)
theorem t168619_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,8,6,11,7,2] [] [] t168619 = true := by
  decide +kernel
def t168618 : CertTree := (.conflictDup 1 4 8 11)
theorem t168618_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,8,6,11,7,2] [] [] t168618 = true := by
  decide +kernel
def t168617 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168617_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,8,6,11,7,2] [12] [] t168617 = true := by
  decide +kernel
def t168616 : CertTree := (.conflictDup 4 6 8 11)
theorem t168616_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,8,6,12,7,2] [] [] t168616 = true := by
  decide +kernel
def t168615 : CertTree := (.conflictDup 0 4 4 6)
theorem t168615_ok : checkTreeNode 12 85 13 [1,3,12,5,10,11,8,6,0,7,2] [] [] t168615 = true := by
  decide +kernel
def t168614 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168614_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,8,6,0,7,2] [12] [] t168614 = true := by
  decide +kernel
def t168613 : CertTree := (.conflictDup 5 7 8 10)
theorem t168613_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,11,6,12,7,2] [] [] t168613 = true := by
  decide +kernel
def t168612 : CertTree := (.conflictDup 2 4 6 8)
theorem t168612_ok : checkTreeNode 12 85 13 [1,3,12,5,10,8,11,6,0,7,2] [] [] t168612 = true := by
  decide +kernel
def t168611 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168611_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,11,6,0,7,2] [12] [] t168611 = true := by
  decide +kernel
def t168610 : CertTree := (.conflictDup 4 6 8 11)
theorem t168610_ok : checkTreeNode 12 85 13 [1,3,0,5,8,12,10,6,11,7,2] [] [] t168610 = true := by
  decide +kernel
def t168609 : CertTree := (.conflictDup 1 4 8 11)
theorem t168609_ok : checkTreeNode 12 85 13 [1,3,12,5,8,0,10,6,11,7,2] [] [] t168609 = true := by
  decide +kernel
def t168608 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168608_ok : checkTreeNode 12 85 13 [1,3,0,5,8,0,10,6,11,7,2] [12] [] t168608 = true := by
  decide +kernel
def t168607 : CertTree := (.conflictDup 5 7 8 11)
theorem t168607_ok : checkTreeNode 12 85 13 [1,3,0,5,8,11,10,6,12,7,2] [] [] t168607 = true := by
  decide +kernel
def t168606 : CertTree := (.conflictDup 0 3 6 8)
theorem t168606_ok : checkTreeNode 12 85 13 [1,3,12,5,8,11,10,6,0,7,2] [] [] t168606 = true := by
  decide +kernel
def t168605 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168605_ok : checkTreeNode 12 85 13 [1,3,0,5,8,11,10,6,0,7,2] [12] [] t168605 = true := by
  decide +kernel
def t168604 : CertTree := (.conflictDup 5 7 8 11)
theorem t168604_ok : checkTreeNode 12 85 13 [1,3,0,5,8,10,11,6,12,7,2] [] [] t168604 = true := by
  decide +kernel
def t168603 : CertTree := (.conflictDup 2 4 6 8)
theorem t168603_ok : checkTreeNode 12 85 13 [1,3,12,5,8,10,11,6,0,7,2] [] [] t168603 = true := by
  decide +kernel
def t168602 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168602_ok : checkTreeNode 12 85 13 [1,3,0,5,8,10,11,6,0,7,2] [12] [] t168602 = true := by
  decide +kernel
def t133351 : CertTree := (.conflictDup 5 7 8 10)
theorem t133351_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,7,9,11,6,2] [] [] t133351 = true := by
  decide +kernel
def t133350 : CertTree := (.conflictDup 3 5 6 8)
theorem t133350_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,7,9,0,6,2] [] [] t133350 = true := by
  decide +kernel
def t133349 : CertTree := (.conflictDup 2 4 6 8)
theorem t133349_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,7,9,0,6,2] [] [] t133349 = true := by
  decide +kernel
def t133348 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133348_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,7,9,0,6,2] [11] [] t133348 = true := by
  decide +kernel
def t133347 : CertTree := (.branch false t168692 [(2,t168693),(5,t168694)])
theorem t133347_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,7,9,11,6,2] [] [] t133347 = true := by
  dsimp only [t133347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168692_ok,t168693_ok,t168694_ok]
  decide +kernel
def t133346 : CertTree := (.branch false t168689 [(2,t168690),(8,t168691)])
theorem t133346_ok : checkTreeNode 12 85 12 [1,3,0,5,10,11,7,9,0,6,2] [] [] t133346 = true := by
  dsimp only [t133346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168689_ok,t168690_ok,t168691_ok]
  decide +kernel
def t133345 : CertTree := (.conflictDup 2 4 6 8)
theorem t133345_ok : checkTreeNode 12 85 12 [1,3,11,5,10,0,7,9,0,6,2] [] [] t133345 = true := by
  decide +kernel
def t133344 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133344_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,7,9,0,6,2] [11] [] t133344 = true := by
  decide +kernel
def t133343 : CertTree := (.conflictDup 6 8 8 10)
theorem t133343_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,10,11,6,2] [] [] t133343 = true := by
  decide +kernel
def t133342 : CertTree := (.conflictDup 3 5 5 7)
theorem t133342_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,7,10,0,6,2] [] [] t133342 = true := by
  decide +kernel
def t133341 : CertTree := (.conflictDup 2 4 5 7)
theorem t133341_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,7,10,0,6,2] [] [] t133341 = true := by
  decide +kernel
def t133340 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133340_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,10,0,6,2] [11] [] t133340 = true := by
  decide +kernel
def t133339 : CertTree := (.conflictDup 4 6 8 11)
theorem t133339_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,7,0,11,6,2] [] [] t133339 = true := by
  decide +kernel
def t133338 : CertTree := (.branch false t168686 [(2,t168687),(8,t168688)])
theorem t133338_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,7,11,0,6,2] [] [] t133338 = true := by
  dsimp only [t133338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168686_ok,t168687_ok,t168688_ok]
  decide +kernel
def t133337 : CertTree := (.conflictDup 2 4 5 7)
theorem t133337_ok : checkTreeNode 12 85 12 [1,3,11,5,10,9,7,0,0,6,2] [] [] t133337 = true := by
  decide +kernel
def t133336 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133336_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,7,0,0,6,2] [11] [] t133336 = true := by
  decide +kernel
def t133335 : CertTree := (.conflictDup 6 8 8 11)
theorem t133335_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,11,10,6,2] [] [] t133335 = true := by
  decide +kernel
def t133334 : CertTree := (.conflictDup 5 7 8 11)
theorem t133334_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,7,0,10,6,2] [] [] t133334 = true := by
  decide +kernel
def t133333 : CertTree := (.conflictDup 2 4 8 10)
theorem t133333_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,7,0,10,6,2] [] [] t133333 = true := by
  decide +kernel
def t133332 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133332_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,0,10,6,2] [11] [] t133332 = true := by
  decide +kernel
def t133331 : CertTree := (.conflictDup 6 8 8 10)
theorem t133331_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,10,11,6,2] [] [] t133331 = true := by
  decide +kernel
def t133330 : CertTree := (.branch false t168683 [(2,t168684),(8,t168685)])
theorem t133330_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,7,10,0,6,2] [] [] t133330 = true := by
  dsimp only [t133330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168683_ok,t168684_ok,t168685_ok]
  decide +kernel
def t133329 : CertTree := (.conflictDup 1 3 3 5)
theorem t133329_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,7,10,0,6,2] [] [] t133329 = true := by
  decide +kernel
def t133328 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133328_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,10,0,6,2] [11] [] t133328 = true := by
  decide +kernel
def t133327 : CertTree := (.conflictDup 4 6 8 11)
theorem t133327_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,7,0,11,6,2] [] [] t133327 = true := by
  decide +kernel
def t133326 : CertTree := (.branch false t168680 [(2,t168681),(8,t168682)])
theorem t133326_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,7,11,0,6,2] [] [] t133326 = true := by
  dsimp only [t133326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168680_ok,t168681_ok,t168682_ok]
  decide +kernel
def t133325 : CertTree := (.conflictDup 1 4 4 6)
theorem t133325_ok : checkTreeNode 12 85 12 [1,3,11,5,9,10,7,0,0,6,2] [] [] t133325 = true := by
  decide +kernel
def t133324 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133324_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,7,0,0,6,2] [11] [] t133324 = true := by
  decide +kernel
def t133323 : CertTree := (.branch false t168677 [(2,t168678),(4,t168679)])
theorem t133323_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,11,10,9,6,2] [] [] t133323 = true := by
  dsimp only [t133323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168677_ok,t168678_ok,t168679_ok]
  decide +kernel
def t133322 : CertTree := (.branch false t168674 [(2,t168675),(6,t168676)])
theorem t133322_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,0,10,9,6,2] [] [] t133322 = true := by
  dsimp only [t133322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168674_ok,t168675_ok,t168676_ok]
  decide +kernel
def t133321 : CertTree := (.conflictDup 0 3 8 10)
theorem t133321_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,0,10,9,6,2] [] [] t133321 = true := by
  decide +kernel
def t133320 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133320_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,0,10,9,6,2] [11] [] t133320 = true := by
  decide +kernel
def t133319 : CertTree := (.conflictDup 5 7 8 11)
theorem t133319_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,11,9,10,6,2] [] [] t133319 = true := by
  decide +kernel
def t133318 : CertTree := (.conflictDup 4 6 8 11)
theorem t133318_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,0,9,10,6,2] [] [] t133318 = true := by
  decide +kernel
def t133317 : CertTree := (.conflictDup 2 4 8 10)
theorem t133317_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,0,9,10,6,2] [] [] t133317 = true := by
  decide +kernel
def t133316 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133316_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,0,9,10,6,2] [11] [] t133316 = true := by
  decide +kernel
def t133315 : CertTree := (.conflictDup 6 8 8 11)
theorem t133315_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,10,9,11,6,2] [] [] t133315 = true := by
  decide +kernel
def t133314 : CertTree := (.branch false t168671 [(2,t168672),(8,t168673)])
theorem t133314_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,10,9,0,6,2] [] [] t133314 = true := by
  dsimp only [t133314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168671_ok,t168672_ok,t168673_ok]
  decide +kernel
def t133313 : CertTree := (.conflictDup 1 4 6 8)
theorem t133313_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,10,9,0,6,2] [] [] t133313 = true := by
  decide +kernel
def t133312 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133312_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,10,9,0,6,2] [11] [] t133312 = true := by
  decide +kernel
def t133311 : CertTree := (.conflictDup 4 6 8 10)
theorem t133311_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,0,9,11,6,2] [] [] t133311 = true := by
  decide +kernel
def t133310 : CertTree := (.branch false t168668 [(2,t168669),(8,t168670)])
theorem t133310_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,11,9,0,6,2] [] [] t133310 = true := by
  dsimp only [t133310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168668_ok,t168669_ok,t168670_ok]
  decide +kernel
def t133309 : CertTree := (.conflictDup 0 3 3 5)
theorem t133309_ok : checkTreeNode 12 85 12 [1,3,11,5,10,7,0,9,0,6,2] [] [] t133309 = true := by
  decide +kernel
def t133308 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133308_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,0,9,0,6,2] [11] [] t133308 = true := by
  decide +kernel
def t133307 : CertTree := (.conflictDup 6 8 8 11)
theorem t133307_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,10,11,6,2] [] [] t133307 = true := by
  decide +kernel
def t133306 : CertTree := (.conflictDup 3 5 5 7)
theorem t133306_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,9,10,0,6,2] [] [] t133306 = true := by
  decide +kernel
def t133305 : CertTree := (.conflictDup 1 4 6 8)
theorem t133305_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,9,10,0,6,2] [] [] t133305 = true := by
  decide +kernel
def t133304 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133304_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,10,0,6,2] [11] [] t133304 = true := by
  decide +kernel
def t133303 : CertTree := (.conflictDup 4 6 8 10)
theorem t133303_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,9,0,11,6,2] [] [] t133303 = true := by
  decide +kernel
def t133302 : CertTree := (.branch false t168665 [(2,t168666),(8,t168667)])
theorem t133302_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,9,11,0,6,2] [] [] t133302 = true := by
  dsimp only [t133302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168665_ok,t168666_ok,t168667_ok]
  decide +kernel
def t133301 : CertTree := (.conflictDup 2 4 5 7)
theorem t133301_ok : checkTreeNode 12 85 12 [1,3,11,5,10,7,9,0,0,6,2] [] [] t133301 = true := by
  decide +kernel
def t133300 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133300_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,9,0,0,6,2] [11] [] t133300 = true := by
  decide +kernel
def t133299 : CertTree := (.conflictDup 3 6 7 9)
theorem t133299_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,10,11,6,2] [] [] t133299 = true := by
  decide +kernel
def t133298 : CertTree := (.conflictDup 3 6 6 8)
theorem t133298_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,11,10,0,6,2] [] [] t133298 = true := by
  decide +kernel
def t133297 : CertTree := (.conflictDup 2 4 4 6)
theorem t133297_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,0,10,0,6,2] [] [] t133297 = true := by
  decide +kernel
def t133296 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133296_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,10,0,6,2] [11] [] t133296 = true := by
  decide +kernel
def t133295 : CertTree := (.conflictDup 5 7 8 10)
theorem t133295_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,10,0,11,6,2] [] [] t133295 = true := by
  decide +kernel
def t133294 : CertTree := (.conflictDup 3 6 6 8)
theorem t133294_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,10,11,0,6,2] [] [] t133294 = true := by
  decide +kernel
def t133293 : CertTree := (.conflictDup 2 4 4 6)
theorem t133293_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,10,0,0,6,2] [] [] t133293 = true := by
  decide +kernel
def t133292 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133292_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,10,0,0,6,2] [11] [] t133292 = true := by
  decide +kernel
def t133291 : CertTree := (.advance 3 5 t168664)
theorem t133291_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,11,10,9,6,2] [] [] t133291 = true := by
  dsimp only [t133291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168664_ok]
  decide +kernel
def t133290 : CertTree := (.advance 3 5 t168663)
theorem t133290_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,0,10,9,6,2] [] [] t133290 = true := by
  dsimp only [t133290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168663_ok]
  decide +kernel
def t133289 : CertTree := (.conflictDup 0 3 8 10)
theorem t133289_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,0,10,9,6,2] [] [] t133289 = true := by
  decide +kernel
def t133288 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133288_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,0,10,9,6,2] [11] [] t133288 = true := by
  decide +kernel
def t133287 : CertTree := (.advance 3 5 t168662)
theorem t133287_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,11,9,6,2] [] [] t133287 = true := by
  dsimp only [t133287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168662_ok]
  decide +kernel
def t133286 : CertTree := (.advance 3 5 t168661)
theorem t133286_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,10,0,9,6,2] [] [] t133286 = true := by
  dsimp only [t133286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168661_ok]
  decide +kernel
def t133285 : CertTree := (.conflictDup 0 3 8 10)
theorem t133285_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,10,0,9,6,2] [] [] t133285 = true := by
  decide +kernel
def t133284 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133284_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,0,9,6,2] [11] [] t133284 = true := by
  decide +kernel
def t133283 : CertTree := (.advance 3 5 t168660)
theorem t133283_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,11,9,10,6,2] [] [] t133283 = true := by
  dsimp only [t133283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168660_ok]
  decide +kernel
def t133282 : CertTree := (.conflictDup 4 6 8 11)
theorem t133282_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,0,9,10,6,2] [] [] t133282 = true := by
  decide +kernel
def t133281 : CertTree := (.conflictDup 2 4 8 10)
theorem t133281_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,0,9,10,6,2] [] [] t133281 = true := by
  decide +kernel
def t133280 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133280_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,0,9,10,6,2] [11] [] t133280 = true := by
  decide +kernel
def t133279 : CertTree := (.conflictDup 6 8 8 11)
theorem t133279_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,9,11,6,2] [] [] t133279 = true := by
  decide +kernel
def t133278 : CertTree := (.advance 3 5 t168659)
theorem t133278_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,10,9,0,6,2] [] [] t133278 = true := by
  dsimp only [t133278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168659_ok]
  decide +kernel
def t133277 : CertTree := (.conflictDup 1 4 6 8)
theorem t133277_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,10,9,0,6,2] [] [] t133277 = true := by
  decide +kernel
def t133276 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133276_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,9,0,6,2] [11] [] t133276 = true := by
  decide +kernel
def t133275 : CertTree := (.conflictDup 4 6 8 10)
theorem t133275_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,0,9,11,6,2] [] [] t133275 = true := by
  decide +kernel
def t133274 : CertTree := (.advance 3 5 t168658)
theorem t133274_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,11,9,0,6,2] [] [] t133274 = true := by
  dsimp only [t133274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168658_ok]
  decide +kernel
def t133273 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t133273_ok : checkTreeNode 12 85 12 [1,3,11,5,7,10,0,9,0,6,2] [] [] t133273 = true := by
  decide +kernel
def t133272 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133272_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,0,9,0,6,2] [11] [] t133272 = true := by
  decide +kernel
def t133271 : CertTree := (.advance 3 5 t168657)
theorem t133271_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,11,10,6,2] [] [] t133271 = true := by
  dsimp only [t133271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168657_ok]
  decide +kernel
def t133270 : CertTree := (.conflictDup 4 6 8 11)
theorem t133270_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,9,0,10,6,2] [] [] t133270 = true := by
  decide +kernel
def t133269 : CertTree := (.conflictDup 2 4 8 10)
theorem t133269_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,9,0,10,6,2] [] [] t133269 = true := by
  decide +kernel
def t133268 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133268_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,0,10,6,2] [11] [] t133268 = true := by
  decide +kernel
def t133267 : CertTree := (.conflictDup 6 8 8 11)
theorem t133267_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,10,11,6,2] [] [] t133267 = true := by
  decide +kernel
def t133266 : CertTree := (.advance 3 5 t168656)
theorem t133266_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,9,10,0,6,2] [] [] t133266 = true := by
  dsimp only [t133266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168656_ok]
  decide +kernel
def t133265 : CertTree := (.conflictDup 1 4 6 8)
theorem t133265_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,9,10,0,6,2] [] [] t133265 = true := by
  decide +kernel
def t133264 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133264_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,10,0,6,2] [11] [] t133264 = true := by
  decide +kernel
def t133263 : CertTree := (.conflictDup 5 7 8 11)
theorem t133263_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,9,0,11,6,2] [] [] t133263 = true := by
  decide +kernel
def t133262 : CertTree := (.advance 3 5 t168655)
theorem t133262_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,9,11,0,6,2] [] [] t133262 = true := by
  dsimp only [t133262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168655_ok]
  decide +kernel
def t133261 : CertTree := (.conflictDup 1 4 5 7)
theorem t133261_ok : checkTreeNode 12 85 12 [1,3,11,5,7,10,9,0,0,6,2] [] [] t133261 = true := by
  decide +kernel
def t133260 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133260_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,9,0,0,6,2] [11] [] t133260 = true := by
  decide +kernel
def t133259 : CertTree := (.conflictDup 3 6 7 9)
theorem t133259_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,0,10,11,6,2] [] [] t133259 = true := by
  decide +kernel
def t133258 : CertTree := (.conflictDup 3 6 6 8)
theorem t133258_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,11,10,0,6,2] [] [] t133258 = true := by
  decide +kernel
def t133257 : CertTree := (.conflictDup 2 4 4 6)
theorem t133257_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,0,10,0,6,2] [] [] t133257 = true := by
  decide +kernel
def t133256 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133256_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,0,10,0,6,2] [11] [] t133256 = true := by
  decide +kernel
def t133255 : CertTree := (.conflictDup 5 7 8 11)
theorem t133255_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,0,11,6,2] [] [] t133255 = true := by
  decide +kernel
def t133254 : CertTree := (.conflictDup 3 6 6 8)
theorem t133254_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,11,0,6,2] [] [] t133254 = true := by
  decide +kernel
def t133253 : CertTree := (.conflictDup 1 4 5 7)
theorem t133253_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,10,0,0,6,2] [] [] t133253 = true := by
  decide +kernel
def t133252 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133252_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,0,0,6,2] [11] [] t133252 = true := by
  decide +kernel
def t133191 : CertTree := (.conflictDup 5 7 7 10)
theorem t133191_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,10,6,8,7,2] [] [] t133191 = true := by
  decide +kernel
def t133190 : CertTree := (.conflictDup 3 5 6 8)
theorem t133190_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,10,6,8,7,2] [] [] t133190 = true := by
  decide +kernel
def t133189 : CertTree := (.conflictDup 0 3 8 10)
theorem t133189_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,10,6,8,7,2] [] [] t133189 = true := by
  decide +kernel
def t133188 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133188_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,10,6,8,7,2] [11] [] t133188 = true := by
  decide +kernel
def t133187 : CertTree := (.conflictDup 6 8 8 11)
theorem t133187_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,11,6,8,7,2] [] [] t133187 = true := by
  decide +kernel
def t133186 : CertTree := (.conflictDup 4 6 7 10)
theorem t133186_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,0,6,8,7,2] [] [] t133186 = true := by
  decide +kernel
def t133185 : CertTree := (.conflictDup 0 3 8 10)
theorem t133185_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,0,6,8,7,2] [] [] t133185 = true := by
  decide +kernel
def t133184 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133184_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,0,6,8,7,2] [11] [] t133184 = true := by
  decide +kernel
def t133183 : CertTree := (.conflictDup 5 7 8 11)
theorem t133183_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,8,6,10,7,2] [] [] t133183 = true := by
  decide +kernel
def t133182 : CertTree := (.conflictDup 3 5 7 9)
theorem t133182_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,8,6,10,7,2] [] [] t133182 = true := by
  decide +kernel
def t133181 : CertTree := (.conflictDup 1 4 8 11)
theorem t133181_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,8,6,10,7,2] [] [] t133181 = true := by
  decide +kernel
def t133180 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133180_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,8,6,10,7,2] [11] [] t133180 = true := by
  decide +kernel
def t133179 : CertTree := (.conflictDup 5 7 8 10)
theorem t133179_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,8,6,11,7,2] [] [] t133179 = true := by
  decide +kernel
def t133178 : CertTree := (.branch false t168620 [(2,t168621),(8,t168622)])
theorem t133178_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,8,6,0,7,2] [] [] t133178 = true := by
  dsimp only [t133178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168620_ok,t168621_ok,t168622_ok]
  decide +kernel
def t133177 : CertTree := (.conflictDup 1 3 6 8)
theorem t133177_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,8,6,0,7,2] [] [] t133177 = true := by
  decide +kernel
def t133176 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133176_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,8,6,0,7,2] [11] [] t133176 = true := by
  decide +kernel
def t133175 : CertTree := (.branch false t168617 [(2,t168618),(5,t168619)])
theorem t133175_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,8,6,11,7,2] [] [] t133175 = true := by
  dsimp only [t133175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168617_ok,t168618_ok,t168619_ok]
  decide +kernel
def t133174 : CertTree := (.branch false t168614 [(2,t168615),(8,t168616)])
theorem t133174_ok : checkTreeNode 12 85 12 [1,3,0,5,10,11,8,6,0,7,2] [] [] t133174 = true := by
  dsimp only [t133174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168614_ok,t168615_ok,t168616_ok]
  decide +kernel
def t133173 : CertTree := (.conflictDup 1 3 6 8)
theorem t133173_ok : checkTreeNode 12 85 12 [1,3,11,5,10,0,8,6,0,7,2] [] [] t133173 = true := by
  decide +kernel
def t133172 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133172_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,8,6,0,7,2] [11] [] t133172 = true := by
  decide +kernel
def t133171 : CertTree := (.conflictDup 5 7 8 11)
theorem t133171_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,11,6,10,7,2] [] [] t133171 = true := by
  decide +kernel
def t133170 : CertTree := (.conflictDup 4 6 8 11)
theorem t133170_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,0,6,10,7,2] [] [] t133170 = true := by
  decide +kernel
def t133169 : CertTree := (.conflictDup 1 4 8 11)
theorem t133169_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,0,6,10,7,2] [] [] t133169 = true := by
  decide +kernel
def t133168 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133168_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,0,6,10,7,2] [11] [] t133168 = true := by
  decide +kernel
def t133167 : CertTree := (.conflictDup 5 7 8 10)
theorem t133167_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,10,6,11,7,2] [] [] t133167 = true := by
  decide +kernel
def t133166 : CertTree := (.conflictDup 3 5 6 8)
theorem t133166_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,10,6,0,7,2] [] [] t133166 = true := by
  decide +kernel
def t133165 : CertTree := (.conflictDup 2 4 6 8)
theorem t133165_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,10,6,0,7,2] [] [] t133165 = true := by
  decide +kernel
def t133164 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133164_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,10,6,0,7,2] [11] [] t133164 = true := by
  decide +kernel
def t133163 : CertTree := (.conflictDup 4 6 8 10)
theorem t133163_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,0,6,11,7,2] [] [] t133163 = true := by
  decide +kernel
def t133162 : CertTree := (.branch false t168611 [(2,t168612),(8,t168613)])
theorem t133162_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,11,6,0,7,2] [] [] t133162 = true := by
  dsimp only [t133162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168611_ok,t168612_ok,t168613_ok]
  decide +kernel
def t133161 : CertTree := (.conflictDup 0 3 3 5)
theorem t133161_ok : checkTreeNode 12 85 12 [1,3,11,5,10,8,0,6,0,7,2] [] [] t133161 = true := by
  decide +kernel
def t133160 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133160_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,0,6,0,7,2] [11] [] t133160 = true := by
  decide +kernel
def t133159 : CertTree := (.conflictDup 1 4 8 10)
theorem t133159_ok : checkTreeNode 12 85 12 [1,3,10,5,0,8,0,6,11,7,2] [] [] t133159 = true := by
  decide +kernel
def t133158 : CertTree := (.conflictDup 0 4 5 7)
theorem t133158_ok : checkTreeNode 12 85 12 [1,3,10,5,0,8,11,6,0,7,2] [] [] t133158 = true := by
  decide +kernel
def t133157 : CertTree := (.conflictDup 0 4 4 6)
theorem t133157_ok : checkTreeNode 12 85 12 [1,3,10,5,11,8,0,6,0,7,2] [] [] t133157 = true := by
  decide +kernel
def t133156 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t133156_ok : checkTreeNode 12 85 12 [1,3,10,5,0,8,0,6,0,7,2] [11] [] t133156 = true := by
  decide +kernel
def t133155 : CertTree := (.conflictDup 6 8 8 10)
theorem t133155_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,11,6,10,7,2] [] [] t133155 = true := by
  decide +kernel
def t133154 : CertTree := (.conflictDup 4 6 8 11)
theorem t133154_ok : checkTreeNode 12 85 12 [1,3,0,5,8,11,0,6,10,7,2] [] [] t133154 = true := by
  decide +kernel
def t133153 : CertTree := (.conflictDup 1 4 8 11)
theorem t133153_ok : checkTreeNode 12 85 12 [1,3,11,5,8,0,0,6,10,7,2] [] [] t133153 = true := by
  decide +kernel
def t133152 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133152_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,0,6,10,7,2] [11] [] t133152 = true := by
  decide +kernel
def t133151 : CertTree := (.branch false t168608 [(2,t168609),(5,t168610)])
theorem t133151_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,10,6,11,7,2] [] [] t133151 = true := by
  dsimp only [t133151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168608_ok,t168609_ok,t168610_ok]
  decide +kernel
def t133150 : CertTree := (.branch false t168605 [(2,t168606),(8,t168607)])
theorem t133150_ok : checkTreeNode 12 85 12 [1,3,0,5,8,11,10,6,0,7,2] [] [] t133150 = true := by
  dsimp only [t133150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168605_ok,t168606_ok,t168607_ok]
  decide +kernel
def t133149 : CertTree := (.conflictDup 2 4 6 8)
theorem t133149_ok : checkTreeNode 12 85 12 [1,3,11,5,8,0,10,6,0,7,2] [] [] t133149 = true := by
  decide +kernel
def t133148 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133148_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,10,6,0,7,2] [11] [] t133148 = true := by
  decide +kernel
def t133147 : CertTree := (.conflictDup 4 6 8 10)
theorem t133147_ok : checkTreeNode 12 85 12 [1,3,0,5,8,10,0,6,11,7,2] [] [] t133147 = true := by
  decide +kernel
def t133146 : CertTree := (.branch false t168602 [(2,t168603),(8,t168604)])
theorem t133146_ok : checkTreeNode 12 85 12 [1,3,0,5,8,10,11,6,0,7,2] [] [] t133146 = true := by
  dsimp only [t133146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168602_ok,t168603_ok,t168604_ok]
  decide +kernel
def t133145 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t133145_ok : checkTreeNode 12 85 12 [1,3,11,5,8,10,0,6,0,7,2] [] [] t133145 = true := by
  decide +kernel
def t133144 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133144_ok : checkTreeNode 12 85 12 [1,3,0,5,8,10,0,6,0,7,2] [11] [] t133144 = true := by
  decide +kernel
def t94896 : CertTree := (.conflictDup 6 8 8 11)
theorem t94896_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,10,9,6,2] [] [] t94896 = true := by
  decide +kernel
def t94895 : CertTree := (.conflictDup 5 7 8 11)
theorem t94895_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,7,0,9,6,2] [] [] t94895 = true := by
  decide +kernel
def t94894 : CertTree := (.conflictDup 3 5 8 10)
theorem t94894_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,7,0,9,6,2] [] [] t94894 = true := by
  decide +kernel
def t94893 : CertTree := (.conflictDup 2 4 8 10)
theorem t94893_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,7,0,9,6,2] [] [] t94893 = true := by
  decide +kernel
def t94892 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t94892_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,0,9,6,2] [10] [] t94892 = true := by
  decide +kernel
def t94891 : CertTree := (.conflictDup 6 8 8 10)
theorem t94891_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,9,10,6,2] [] [] t94891 = true := by
  decide +kernel
def t94890 : CertTree := (.branch false t133348 [(2,t133349),(4,t133350),(8,t133351)])
theorem t94890_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,7,9,0,6,2] [] [] t94890 = true := by
  dsimp only [t94890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133348_ok,t133349_ok,t133350_ok,t133351_ok]
  decide +kernel
def t94889 : CertTree := (.branch false t133344 [(2,t133345),(5,t133346),(8,t133347)])
theorem t94889_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,7,9,0,6,2] [] [] t94889 = true := by
  dsimp only [t94889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133344_ok,t133345_ok,t133346_ok,t133347_ok]
  decide +kernel
def t94888 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t94888_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,7,9,0,6,2] [] [] t94888 = true := by
  decide +kernel
def t94887 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94887_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,9,0,6,2] [10] [] t94887 = true := by
  decide +kernel
def t94886 : CertTree := (.conflictDup 5 7 8 10)
theorem t94886_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,0,10,6,2] [] [] t94886 = true := by
  decide +kernel
def t94885 : CertTree := (.branch false t133340 [(2,t133341),(4,t133342),(8,t133343)])
theorem t94885_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,10,0,6,2] [] [] t94885 = true := by
  dsimp only [t94885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133340_ok,t133341_ok,t133342_ok,t133343_ok]
  decide +kernel
def t94884 : CertTree := (.branch false t133336 [(2,t133337),(7,t133338),(8,t133339)])
theorem t94884_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,7,0,0,6,2] [] [] t94884 = true := by
  dsimp only [t94884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133336_ok,t133337_ok,t133338_ok,t133339_ok]
  decide +kernel
def t94883 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t94883_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,7,0,0,6,2] [] [] t94883 = true := by
  decide +kernel
def t94882 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94882_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,0,0,6,2] [10] [] t94882 = true := by
  decide +kernel
def t94881 : CertTree := (.branch false t133332 [(2,t133333),(5,t133334),(7,t133335)])
theorem t94881_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,0,10,6,2] [] [] t94881 = true := by
  dsimp only [t94881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133332_ok,t133333_ok,t133334_ok,t133335_ok]
  decide +kernel
def t94880 : CertTree := (.branch false t133328 [(2,t133329),(5,t133330),(8,t133331)])
theorem t94880_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,10,0,6,2] [] [] t94880 = true := by
  dsimp only [t94880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133328_ok,t133329_ok,t133330_ok,t133331_ok]
  decide +kernel
def t94879 : CertTree := (.branch false t133324 [(2,t133325),(7,t133326),(8,t133327)])
theorem t94879_ok : checkTreeNode 12 85 11 [1,3,0,5,9,10,7,0,0,6,2] [] [] t94879 = true := by
  dsimp only [t94879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133324_ok,t133325_ok,t133326_ok,t133327_ok]
  decide +kernel
def t94878 : CertTree := (.conflictDup 0 3 3 5)
theorem t94878_ok : checkTreeNode 12 85 11 [1,3,10,5,9,0,7,0,0,6,2] [] [] t94878 = true := by
  decide +kernel
def t94877 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94877_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,0,0,6,2] [10] [] t94877 = true := by
  decide +kernel
def t94876 : CertTree := (.branch false t133320 [(2,t133321),(4,t133322),(6,t133323)])
theorem t94876_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,10,9,6,2] [] [] t94876 = true := by
  dsimp only [t94876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133320_ok,t133321_ok,t133322_ok,t133323_ok]
  decide +kernel
def t94875 : CertTree := (.conflictDup 5 7 8 11)
theorem t94875_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,10,0,9,6,2] [] [] t94875 = true := by
  decide +kernel
def t94874 : CertTree := (.conflictDup 4 6 8 11)
theorem t94874_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,0,0,9,6,2] [] [] t94874 = true := by
  decide +kernel
def t94873 : CertTree := (.conflictDup 2 4 8 10)
theorem t94873_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,0,0,9,6,2] [] [] t94873 = true := by
  decide +kernel
def t94872 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t94872_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,0,9,6,2] [10] [] t94872 = true := by
  decide +kernel
def t94871 : CertTree := (.branch false t133316 [(2,t133317),(4,t133318),(6,t133319)])
theorem t94871_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,9,10,6,2] [] [] t94871 = true := by
  dsimp only [t94871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133316_ok,t133317_ok,t133318_ok,t133319_ok]
  decide +kernel
def t94870 : CertTree := (.branch false t133312 [(2,t133313),(4,t133314),(8,t133315)])
theorem t94870_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,10,9,0,6,2] [] [] t94870 = true := by
  dsimp only [t94870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133312_ok,t133313_ok,t133314_ok,t133315_ok]
  decide +kernel
def t94869 : CertTree := (.branch false t133308 [(2,t133309),(6,t133310),(8,t133311)])
theorem t94869_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,0,9,0,6,2] [] [] t94869 = true := by
  dsimp only [t94869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133308_ok,t133309_ok,t133310_ok,t133311_ok]
  decide +kernel
def t94868 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t94868_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,0,9,0,6,2] [] [] t94868 = true := by
  decide +kernel
def t94867 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94867_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,9,0,6,2] [10] [] t94867 = true := by
  decide +kernel
def t94866 : CertTree := (.conflictDup 5 7 8 10)
theorem t94866_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,0,10,6,2] [] [] t94866 = true := by
  decide +kernel
def t94865 : CertTree := (.branch false t133304 [(2,t133305),(4,t133306),(8,t133307)])
theorem t94865_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,10,0,6,2] [] [] t94865 = true := by
  dsimp only [t94865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133304_ok,t133305_ok,t133306_ok,t133307_ok]
  decide +kernel
def t94864 : CertTree := (.branch false t133300 [(2,t133301),(7,t133302),(8,t133303)])
theorem t94864_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,9,0,0,6,2] [] [] t94864 = true := by
  dsimp only [t94864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133300_ok,t133301_ok,t133302_ok,t133303_ok]
  decide +kernel
def t94863 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t94863_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,9,0,0,6,2] [] [] t94863 = true := by
  decide +kernel
def t94862 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94862_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,0,0,6,2] [10] [] t94862 = true := by
  decide +kernel
def t94861 : CertTree := (.conflictDup 4 6 8 10)
theorem t94861_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,0,10,6,2] [] [] t94861 = true := by
  decide +kernel
def t94860 : CertTree := (.branch false t133296 [(2,t133297),(6,t133298),(8,t133299)])
theorem t94860_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,10,0,6,2] [] [] t94860 = true := by
  dsimp only [t94860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133296_ok,t133297_ok,t133298_ok,t133299_ok]
  decide +kernel
def t94859 : CertTree := (.branch false t133292 [(2,t133293),(7,t133294),(8,t133295)])
theorem t94859_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,10,0,0,6,2] [] [] t94859 = true := by
  dsimp only [t94859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133292_ok,t133293_ok,t133294_ok,t133295_ok]
  decide +kernel
def t94858 : CertTree := (.conflictDup 0 3 3 5)
theorem t94858_ok : checkTreeNode 12 85 11 [1,3,10,5,9,7,0,0,0,6,2] [] [] t94858 = true := by
  decide +kernel
def t94857 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t94857_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,0,0,6,2] [10] [] t94857 = true := by
  decide +kernel
def t94856 : CertTree := (.branch false t133288 [(2,t133289),(5,t133290),(6,t133291)])
theorem t94856_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,10,9,6,2] [] [] t94856 = true := by
  dsimp only [t94856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133288_ok,t133289_ok,t133290_ok,t133291_ok]
  decide +kernel
def t94855 : CertTree := (.branch false t133284 [(2,t133285),(5,t133286),(7,t133287)])
theorem t94855_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,10,0,9,6,2] [] [] t94855 = true := by
  dsimp only [t94855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133284_ok,t133285_ok,t133286_ok,t133287_ok]
  decide +kernel
def t94854 : CertTree := (.conflictDup 4 6 8 11)
theorem t94854_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,0,0,9,6,2] [] [] t94854 = true := by
  decide +kernel
def t94853 : CertTree := (.conflictDup 2 4 8 10)
theorem t94853_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,0,0,9,6,2] [] [] t94853 = true := by
  decide +kernel
def t94852 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t94852_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,0,9,6,2] [10] [] t94852 = true := by
  decide +kernel
def t94851 : CertTree := (.branch false t133280 [(2,t133281),(5,t133282),(6,t133283)])
theorem t94851_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,9,10,6,2] [] [] t94851 = true := by
  dsimp only [t94851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133280_ok,t133281_ok,t133282_ok,t133283_ok]
  decide +kernel
def t94850 : CertTree := (.branch false t133276 [(2,t133277),(5,t133278),(8,t133279)])
theorem t94850_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,10,9,0,6,2] [] [] t94850 = true := by
  dsimp only [t94850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133276_ok,t133277_ok,t133278_ok,t133279_ok]
  decide +kernel
def t94849 : CertTree := (.branch false t133272 [(2,t133273),(6,t133274),(8,t133275)])
theorem t94849_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,0,9,0,6,2] [] [] t94849 = true := by
  dsimp only [t94849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133272_ok,t133273_ok,t133274_ok,t133275_ok]
  decide +kernel
def t94848 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t94848_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,0,9,0,6,2] [] [] t94848 = true := by
  decide +kernel
def t94847 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94847_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,9,0,6,2] [10] [] t94847 = true := by
  decide +kernel
def t94846 : CertTree := (.branch false t133268 [(2,t133269),(5,t133270),(7,t133271)])
theorem t94846_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,0,10,6,2] [] [] t94846 = true := by
  dsimp only [t94846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133268_ok,t133269_ok,t133270_ok,t133271_ok]
  decide +kernel
def t94845 : CertTree := (.branch false t133264 [(2,t133265),(5,t133266),(8,t133267)])
theorem t94845_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,10,0,6,2] [] [] t94845 = true := by
  dsimp only [t94845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133264_ok,t133265_ok,t133266_ok,t133267_ok]
  decide +kernel
def t94844 : CertTree := (.branch false t133260 [(2,t133261),(7,t133262),(8,t133263)])
theorem t94844_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,9,0,0,6,2] [] [] t94844 = true := by
  dsimp only [t94844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133260_ok,t133261_ok,t133262_ok,t133263_ok]
  decide +kernel
def t94843 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t94843_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,9,0,0,6,2] [] [] t94843 = true := by
  decide +kernel
def t94842 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94842_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,0,0,6,2] [10] [] t94842 = true := by
  decide +kernel
def t94841 : CertTree := (.conflictDup 4 6 8 10)
theorem t94841_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,0,10,6,2] [] [] t94841 = true := by
  decide +kernel
def t94840 : CertTree := (.branch false t133256 [(2,t133257),(6,t133258),(8,t133259)])
theorem t94840_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,10,0,6,2] [] [] t94840 = true := by
  dsimp only [t94840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133256_ok,t133257_ok,t133258_ok,t133259_ok]
  decide +kernel
def t94839 : CertTree := (.branch false t133252 [(2,t133253),(7,t133254),(8,t133255)])
theorem t94839_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,10,0,0,6,2] [] [] t94839 = true := by
  dsimp only [t94839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133252_ok,t133253_ok,t133254_ok,t133255_ok]
  decide +kernel
def t94838 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t94838_ok : checkTreeNode 12 85 11 [1,3,10,5,7,9,0,0,0,6,2] [] [] t94838 = true := by
  decide +kernel
def t94837 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t94837_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,0,0,6,2] [10] [] t94837 = true := by
  decide +kernel
def t94733 : CertTree := (.branch false t133188 [(2,t133189),(4,t133190),(5,t133191)])
theorem t94733_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,10,6,8,7,2] [] [] t94733 = true := by
  dsimp only [t94733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133188_ok,t133189_ok,t133190_ok,t133191_ok]
  decide +kernel
def t94732 : CertTree := (.branch false t133184 [(2,t133185),(4,t133186),(6,t133187)])
theorem t94732_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,0,6,8,7,2] [] [] t94732 = true := by
  dsimp only [t94732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133184_ok,t133185_ok,t133186_ok,t133187_ok]
  decide +kernel
def t94731 : CertTree := (.conflictDup 3 5 8 10)
theorem t94731_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,0,6,8,7,2] [] [] t94731 = true := by
  decide +kernel
def t94730 : CertTree := (.conflictDup 2 4 8 10)
theorem t94730_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,0,6,8,7,2] [] [] t94730 = true := by
  decide +kernel
def t94729 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t94729_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,0,6,8,7,2] [10] [] t94729 = true := by
  decide +kernel
def t94728 : CertTree := (.branch false t133180 [(2,t133181),(4,t133182),(5,t133183)])
theorem t94728_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,8,6,10,7,2] [] [] t94728 = true := by
  dsimp only [t94728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133180_ok,t133181_ok,t133182_ok,t133183_ok]
  decide +kernel
def t94727 : CertTree := (.branch false t133176 [(2,t133177),(4,t133178),(8,t133179)])
theorem t94727_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,8,6,0,7,2] [] [] t94727 = true := by
  dsimp only [t94727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133176_ok,t133177_ok,t133178_ok,t133179_ok]
  decide +kernel
def t94726 : CertTree := (.branch false t133172 [(2,t133173),(5,t133174),(8,t133175)])
theorem t94726_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,8,6,0,7,2] [] [] t94726 = true := by
  dsimp only [t94726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133172_ok,t133173_ok,t133174_ok,t133175_ok]
  decide +kernel
def t94725 : CertTree := (.conflictDup 0 3 6 8)
theorem t94725_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,8,6,0,7,2] [] [] t94725 = true := by
  decide +kernel
def t94724 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94724_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,8,6,0,7,2] [10] [] t94724 = true := by
  decide +kernel
def t94723 : CertTree := (.branch false t133168 [(2,t133169),(4,t133170),(6,t133171)])
theorem t94723_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,6,10,7,2] [] [] t94723 = true := by
  dsimp only [t94723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133168_ok,t133169_ok,t133170_ok,t133171_ok]
  decide +kernel
def t94722 : CertTree := (.branch false t133164 [(2,t133165),(4,t133166),(8,t133167)])
theorem t94722_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,10,6,0,7,2] [] [] t94722 = true := by
  dsimp only [t94722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133164_ok,t133165_ok,t133166_ok,t133167_ok]
  decide +kernel
def t94721 : CertTree := (.branch false t133160 [(2,t133161),(6,t133162),(8,t133163)])
theorem t94721_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,0,6,0,7,2] [] [] t94721 = true := by
  dsimp only [t94721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133160_ok,t133161_ok,t133162_ok,t133163_ok]
  decide +kernel
def t94720 : CertTree := (.branch false t133156 [(4,t133157),(6,t133158),(8,t133159)])
theorem t94720_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,0,6,0,7,2] [] [] t94720 = true := by
  dsimp only [t94720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133156_ok,t133157_ok,t133158_ok,t133159_ok]
  decide +kernel
def t94719 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94719_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,6,0,7,2] [10] [] t94719 = true := by
  decide +kernel
def t94718 : CertTree := (.branch false t133152 [(2,t133153),(5,t133154),(6,t133155)])
theorem t94718_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,0,6,10,7,2] [] [] t94718 = true := by
  dsimp only [t94718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133152_ok,t133153_ok,t133154_ok,t133155_ok]
  decide +kernel
def t94717 : CertTree := (.branch false t133148 [(2,t133149),(5,t133150),(8,t133151)])
theorem t94717_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,10,6,0,7,2] [] [] t94717 = true := by
  dsimp only [t94717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133148_ok,t133149_ok,t133150_ok,t133151_ok]
  decide +kernel
def t94716 : CertTree := (.branch false t133144 [(2,t133145),(6,t133146),(8,t133147)])
theorem t94716_ok : checkTreeNode 12 85 11 [1,3,0,5,8,10,0,6,0,7,2] [] [] t94716 = true := by
  dsimp only [t94716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133144_ok,t133145_ok,t133146_ok,t133147_ok]
  decide +kernel
def t94715 : CertTree := (.conflictDup 1 3 3 5)
theorem t94715_ok : checkTreeNode 12 85 11 [1,3,10,5,8,0,0,6,0,7,2] [] [] t94715 = true := by
  decide +kernel
def t94714 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94714_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,0,6,0,7,2] [10] [] t94714 = true := by
  decide +kernel
def t57851 : CertTree := (.branch false t94892 [(2,t94893),(4,t94894),(5,t94895),(7,t94896)])
theorem t57851_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,0,9,6,2] [] [] t57851 = true := by
  dsimp only [t57851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94892_ok,t94893_ok,t94894_ok,t94895_ok,t94896_ok]
  decide +kernel
def t57850 : CertTree := (.branch false t94887 [(2,t94888),(4,t94889),(5,t94890),(8,t94891)])
theorem t57850_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,9,0,6,2] [] [] t57850 = true := by
  dsimp only [t57850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94887_ok,t94888_ok,t94889_ok,t94890_ok,t94891_ok]
  decide +kernel
def t57849 : CertTree := (.branch false t94882 [(2,t94883),(4,t94884),(7,t94885),(8,t94886)])
theorem t57849_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,7,0,0,6,2] [] [] t57849 = true := by
  dsimp only [t57849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94882_ok,t94883_ok,t94884_ok,t94885_ok,t94886_ok]
  decide +kernel
def t57848 : CertTree := (.branch false t94877 [(2,t94878),(5,t94879),(7,t94880),(8,t94881)])
theorem t57848_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,7,0,0,6,2] [] [] t57848 = true := by
  dsimp only [t57848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94877_ok,t94878_ok,t94879_ok,t94880_ok,t94881_ok]
  decide +kernel
def t57847 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t57847_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,7,0,0,6,2] [] [] t57847 = true := by
  decide +kernel
def t57846 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t57846_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,0,0,6,2] [9] [] t57846 = true := by
  decide +kernel
def t57845 : CertTree := (.branch false t94872 [(2,t94873),(4,t94874),(6,t94875),(7,t94876)])
theorem t57845_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,0,9,6,2] [] [] t57845 = true := by
  dsimp only [t57845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94872_ok,t94873_ok,t94874_ok,t94875_ok,t94876_ok]
  decide +kernel
def t57844 : CertTree := (.branch false t94867 [(2,t94868),(4,t94869),(6,t94870),(8,t94871)])
theorem t57844_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,9,0,6,2] [] [] t57844 = true := by
  dsimp only [t57844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94867_ok,t94868_ok,t94869_ok,t94870_ok,t94871_ok]
  decide +kernel
def t57843 : CertTree := (.branch false t94862 [(2,t94863),(4,t94864),(7,t94865),(8,t94866)])
theorem t57843_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,9,0,0,6,2] [] [] t57843 = true := by
  dsimp only [t57843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94862_ok,t94863_ok,t94864_ok,t94865_ok,t94866_ok]
  decide +kernel
def t57842 : CertTree := (.branch false t94857 [(2,t94858),(6,t94859),(7,t94860),(8,t94861)])
theorem t57842_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,0,0,0,6,2] [] [] t57842 = true := by
  dsimp only [t57842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94857_ok,t94858_ok,t94859_ok,t94860_ok,t94861_ok]
  decide +kernel
def t57841 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t57841_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,0,0,0,6,2] [] [] t57841 = true := by
  decide +kernel
def t57840 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t57840_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,0,0,6,2] [9] [] t57840 = true := by
  decide +kernel
def t57839 : CertTree := (.branch false t94852 [(2,t94853),(5,t94854),(6,t94855),(7,t94856)])
theorem t57839_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,0,9,6,2] [] [] t57839 = true := by
  dsimp only [t57839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94852_ok,t94853_ok,t94854_ok,t94855_ok,t94856_ok]
  decide +kernel
def t57838 : CertTree := (.branch false t94847 [(2,t94848),(5,t94849),(6,t94850),(8,t94851)])
theorem t57838_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,9,0,6,2] [] [] t57838 = true := by
  dsimp only [t57838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94847_ok,t94848_ok,t94849_ok,t94850_ok,t94851_ok]
  decide +kernel
def t57837 : CertTree := (.branch false t94842 [(2,t94843),(5,t94844),(7,t94845),(8,t94846)])
theorem t57837_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,9,0,0,6,2] [] [] t57837 = true := by
  dsimp only [t57837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94842_ok,t94843_ok,t94844_ok,t94845_ok,t94846_ok]
  decide +kernel
def t57836 : CertTree := (.branch false t94837 [(2,t94838),(6,t94839),(7,t94840),(8,t94841)])
theorem t57836_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,0,0,0,6,2] [] [] t57836 = true := by
  dsimp only [t57836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94837_ok,t94838_ok,t94839_ok,t94840_ok,t94841_ok]
  decide +kernel
def t57835 : CertTree := (.conflictDup 1 3 3 5)
theorem t57835_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,0,0,0,6,2] [] [] t57835 = true := by
  decide +kernel
def t57834 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t57834_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,0,0,6,2] [9] [] t57834 = true := by
  decide +kernel
def t57755 : CertTree := (.branch false t94729 [(2,t94730),(4,t94731),(5,t94732),(6,t94733)])
theorem t57755_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,6,8,7,2] [] [] t57755 = true := by
  dsimp only [t57755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94729_ok,t94730_ok,t94731_ok,t94732_ok,t94733_ok]
  decide +kernel
def t57754 : CertTree := (.branch false t94724 [(2,t94725),(4,t94726),(5,t94727),(8,t94728)])
theorem t57754_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,8,6,0,7,2] [] [] t57754 = true := by
  dsimp only [t57754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94724_ok,t94725_ok,t94726_ok,t94727_ok,t94728_ok]
  decide +kernel
def t57753 : CertTree := (.branch false t94719 [(2,t94720),(4,t94721),(6,t94722),(8,t94723)])
theorem t57753_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,6,0,7,2] [] [] t57753 = true := by
  dsimp only [t57753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94719_ok,t94720_ok,t94721_ok,t94722_ok,t94723_ok]
  decide +kernel
def t57752 : CertTree := (.branch false t94714 [(2,t94715),(5,t94716),(6,t94717),(8,t94718)])
theorem t57752_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,0,6,0,7,2] [] [] t57752 = true := by
  dsimp only [t57752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94714_ok,t94715_ok,t94716_ok,t94717_ok,t94718_ok]
  decide +kernel
def t30799 : CertTree := (.branch false t57846 [(2,t57847),(4,t57848),(5,t57849),(7,t57850),(8,t57851)])
theorem t30799_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,0,0,6,2] [] [] t30799 = true := by
  dsimp only [t30799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57846_ok,t57847_ok,t57848_ok,t57849_ok,t57850_ok,t57851_ok]
  decide +kernel
def t30798 : CertTree := (.branch false t57840 [(2,t57841),(4,t57842),(6,t57843),(7,t57844),(8,t57845)])
theorem t30798_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,0,0,6,2] [] [] t30798 = true := by
  dsimp only [t30798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57840_ok,t57841_ok,t57842_ok,t57843_ok,t57844_ok,t57845_ok]
  decide +kernel
def t30797 : CertTree := (.branch false t57834 [(2,t57835),(5,t57836),(6,t57837),(7,t57838),(8,t57839)])
theorem t30797_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,0,0,6,2] [] [] t30797 = true := by
  dsimp only [t30797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57834_ok,t57835_ok,t57836_ok,t57837_ok,t57838_ok,t57839_ok]
  decide +kernel
def t30766 : CertTree := (.advance 9 11 t57755)
theorem t30766_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,6,8,7,2] [] [] t30766 = true := by
  dsimp only [t30766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57755_ok]
  decide +kernel
def t30765 : CertTree := (.advance 9 11 t57754)
theorem t30765_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,8,6,0,7,2] [] [] t30765 = true := by
  dsimp only [t30765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57754_ok]
  decide +kernel
def t30764 : CertTree := (.advance 9 11 t57753)
theorem t30764_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,0,6,0,7,2] [] [] t30764 = true := by
  dsimp only [t30764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57753_ok]
  decide +kernel
def t30763 : CertTree := (.advance 9 11 t57752)
theorem t30763_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,0,6,0,7,2] [] [] t30763 = true := by
  dsimp only [t30763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57752_ok]
  decide +kernel
def t30762 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t30762_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,0,6,0,7,2] [] [] t30762 = true := by
  decide +kernel
def t30761 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t30761_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,6,0,7,2] [8] [] t30761 = true := by
  decide +kernel
def t15474 : CertTree := (.advance 9 11 t30799)
theorem t15474_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,7,0,0,6,2] [] [] t15474 = true := by
  dsimp only [t15474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30799_ok]
  decide +kernel
def t15473 : CertTree := (.advance 9 11 t30798)
theorem t15473_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,0,0,0,6,2] [] [] t15473 = true := by
  dsimp only [t15473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30798_ok]
  decide +kernel
def t15472 : CertTree := (.advance 9 11 t30797)
theorem t15472_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,0,0,0,6,2] [] [] t15472 = true := by
  dsimp only [t15472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30797_ok]
  decide +kernel
def t15471 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t15471_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,0,0,0,6,2] [] [] t15471 = true := by
  decide +kernel
def t15470 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t15470_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,0,0,6,2] [7] [] t15470 = true := by
  decide +kernel
def t15462 : CertTree := (.branch false t30761 [(2,t30762),(4,t30763),(5,t30764),(6,t30765),(8,t30766)])
theorem t15462_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,6,0,7,2] [] [] t15462 = true := by
  dsimp only [t15462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30761_ok,t30762_ok,t30763_ok,t30764_ok,t30765_ok,t30766_ok]
  decide +kernel
end Pure12L85
