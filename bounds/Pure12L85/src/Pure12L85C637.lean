import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207046 : CertTree := (.conflictDup 6 8 8 11)
theorem t207046_ok : checkTreeNode 12 85 15 [2,1,0,9,8,5,7,14,11,4,6] [] [] t207046 = true := by
  decide +kernel
def t207045 : CertTree := (.conflictDup 1 3 8 10)
theorem t207045_ok : checkTreeNode 12 85 15 [2,1,14,9,8,5,7,0,11,4,6] [] [] t207045 = true := by
  decide +kernel
def t207044 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207044_ok : checkTreeNode 12 85 15 [2,1,0,9,8,5,7,0,11,4,6] [14] [] t207044 = true := by
  decide +kernel
def t198649 : CertTree := (.branch false t207044 [(2,t207045),(7,t207046)])
theorem t198649_ok : checkTreeNode 12 85 14 [2,1,0,9,8,5,7,0,11,4,6] [] [] t198649 = true := by
  dsimp only [t198649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207044_ok,t207045_ok,t207046_ok]
  decide +kernel
def t198648 : CertTree := (.conflictDup 5 7 8 11)
theorem t198648_ok : checkTreeNode 12 85 14 [2,1,0,7,9,5,13,11,8,4,6] [] [] t198648 = true := by
  decide +kernel
def t198647 : CertTree := (.conflictDup 2 5 7 11)
theorem t198647_ok : checkTreeNode 12 85 14 [2,1,13,7,9,5,0,11,8,4,6] [] [] t198647 = true := by
  decide +kernel
def t198646 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198646_ok : checkTreeNode 12 85 14 [2,1,0,7,9,5,0,11,8,4,6] [13] [] t198646 = true := by
  decide +kernel
def t179716 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t179716_ok : checkTreeNode 12 85 13 [2,1,0,9,0,5,8,12,7,4,6] [] [] t179716 = true := by
  decide +kernel
def t179715 : CertTree := (.conflictDup 4 6 8 11)
theorem t179715_ok : checkTreeNode 12 85 13 [2,1,0,9,12,5,8,0,7,4,6] [] [] t179715 = true := by
  decide +kernel
def t179714 : CertTree := (.conflictDup 1 3 5 7)
theorem t179714_ok : checkTreeNode 12 85 13 [2,1,12,9,0,5,8,0,7,4,6] [] [] t179714 = true := by
  decide +kernel
def t179713 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179713_ok : checkTreeNode 12 85 13 [2,1,0,9,0,5,8,0,7,4,6] [12] [] t179713 = true := by
  decide +kernel
def t179712 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t179712_ok : checkTreeNode 12 85 13 [2,1,0,8,0,5,9,12,7,4,6] [] [] t179712 = true := by
  decide +kernel
def t179711 : CertTree := (.conflictDup 4 6 8 11)
theorem t179711_ok : checkTreeNode 12 85 13 [2,1,0,8,12,5,9,0,7,4,6] [] [] t179711 = true := by
  decide +kernel
def t179710 : CertTree := (.dual 10001 [(1429,p 0x1525071a3148),(1428,p 0x25081a2948)] [])
theorem t179710_ok : checkTreeNode 12 85 13 [2,1,12,8,0,5,9,0,7,4,6] [] [] t179710 = true := by
  decide +kernel
def t179709 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179709_ok : checkTreeNode 12 85 13 [2,1,0,8,0,5,9,0,7,4,6] [12] [] t179709 = true := by
  decide +kernel
def t179708 : CertTree := (.advance 4 6 t198649)
theorem t179708_ok : checkTreeNode 12 85 13 [2,1,0,9,8,5,7,0,11,4,6] [] [] t179708 = true := by
  dsimp only [t179708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198649_ok]
  decide +kernel
def t179707 : CertTree := (.branch false t198646 [(2,t198647),(6,t198648)])
theorem t179707_ok : checkTreeNode 12 85 13 [2,1,0,7,9,5,0,11,8,4,6] [] [] t179707 = true := by
  dsimp only [t179707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198646_ok,t198647_ok,t198648_ok]
  decide +kernel
def t179706 : CertTree := (.conflictDup 5 8 8 11)
theorem t179706_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,9,8,12,4,6] [] [] t179706 = true := by
  decide +kernel
def t179705 : CertTree := (.conflictDup 0 4 5 8)
theorem t179705_ok : checkTreeNode 12 85 13 [2,1,12,7,11,5,9,8,0,4,6] [] [] t179705 = true := by
  decide +kernel
def t179704 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179704_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,9,8,0,4,6] [12] [] t179704 = true := by
  decide +kernel
def t179703 : CertTree := (.conflictDup 5 8 8 11)
theorem t179703_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,8,9,12,4,6] [] [] t179703 = true := by
  decide +kernel
def t179702 : CertTree := (.conflictDup 0 4 5 8)
theorem t179702_ok : checkTreeNode 12 85 13 [2,1,12,7,11,5,8,9,0,4,6] [] [] t179702 = true := by
  decide +kernel
def t179701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179701_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,8,9,0,4,6] [12] [] t179701 = true := by
  decide +kernel
def t147518 : CertTree := (.branch false t179713 [(2,t179714),(4,t179715),(7,t179716)])
theorem t147518_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,8,0,7,4,6] [] [] t147518 = true := by
  dsimp only [t147518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179713_ok,t179714_ok,t179715_ok,t179716_ok]
  decide +kernel
def t147517 : CertTree := (.branch false t179709 [(2,t179710),(4,t179711),(7,t179712)])
theorem t147517_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,0,7,4,6] [] [] t147517 = true := by
  dsimp only [t147517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179709_ok,t179710_ok,t179711_ok,t179712_ok]
  decide +kernel
def t147516 : CertTree := (.conflictDup 6 8 8 10)
theorem t147516_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,8,7,11,4,6] [] [] t147516 = true := by
  decide +kernel
def t147515 : CertTree := (.conflictDup 3 5 5 8)
theorem t147515_ok : checkTreeNode 12 85 12 [2,1,0,11,9,5,8,7,0,4,6] [] [] t147515 = true := by
  decide +kernel
def t147514 : CertTree := (.conflictDup 0 3 4 6)
theorem t147514_ok : checkTreeNode 12 85 12 [2,1,11,0,9,5,8,7,0,4,6] [] [] t147514 = true := by
  decide +kernel
def t147513 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147513_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,8,7,0,4,6] [11] [] t147513 = true := by
  decide +kernel
def t147512 : CertTree := (.conflictDup 6 8 8 10)
theorem t147512_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,8,7,11,4,6] [] [] t147512 = true := by
  decide +kernel
def t147511 : CertTree := (.conflictDup 3 5 5 8)
theorem t147511_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,8,7,0,4,6] [] [] t147511 = true := by
  decide +kernel
def t147510 : CertTree := (.conflictDup 2 4 5 8)
theorem t147510_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,8,7,0,4,6] [] [] t147510 = true := by
  decide +kernel
def t147509 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147509_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,8,7,0,4,6] [11] [] t147509 = true := by
  decide +kernel
def t147508 : CertTree := (.conflictDup 5 8 8 11)
theorem t147508_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,9,7,11,4,6] [] [] t147508 = true := by
  decide +kernel
def t147507 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t147507_ok : checkTreeNode 12 85 12 [2,1,0,11,8,5,9,7,0,4,6] [] [] t147507 = true := by
  decide +kernel
def t147506 : CertTree := (.conflictDup 0 3 5 7)
theorem t147506_ok : checkTreeNode 12 85 12 [2,1,11,0,8,5,9,7,0,4,6] [] [] t147506 = true := by
  decide +kernel
def t147505 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147505_ok : checkTreeNode 12 85 12 [2,1,0,0,8,5,9,7,0,4,6] [11] [] t147505 = true := by
  decide +kernel
def t147504 : CertTree := (.conflictDup 3 6 7 10)
theorem t147504_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,0,7,11,4,6] [] [] t147504 = true := by
  decide +kernel
def t147503 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t147503_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,11,7,0,4,6] [] [] t147503 = true := by
  decide +kernel
def t147502 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147502_ok : checkTreeNode 12 85 12 [2,1,11,9,8,5,0,7,0,4,6] [] [] t147502 = true := by
  decide +kernel
def t147501 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147501_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,0,7,0,4,6] [11] [] t147501 = true := by
  decide +kernel
def t147500 : CertTree := (.conflictDup 5 8 8 11)
theorem t147500_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,7,11,4,6] [] [] t147500 = true := by
  decide +kernel
def t147499 : CertTree := (.conflictDup 4 6 6 8)
theorem t147499_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,9,7,0,4,6] [] [] t147499 = true := by
  decide +kernel
def t147498 : CertTree := (.conflictDup 0 3 5 7)
theorem t147498_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,9,7,0,4,6] [] [] t147498 = true := by
  decide +kernel
def t147497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147497_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,9,7,0,4,6] [11] [] t147497 = true := by
  decide +kernel
def t147496 : CertTree := (.conflictDup 3 6 7 10)
theorem t147496_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,0,7,11,4,6] [] [] t147496 = true := by
  decide +kernel
def t147495 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t147495_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,11,7,0,4,6] [] [] t147495 = true := by
  decide +kernel
def t147494 : CertTree := (.conflictDup 0 3 4 6)
theorem t147494_ok : checkTreeNode 12 85 12 [2,1,11,8,9,5,0,7,0,4,6] [] [] t147494 = true := by
  decide +kernel
def t147493 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147493_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,0,7,0,4,6] [11] [] t147493 = true := by
  decide +kernel
def t147492 : CertTree := (.conflictDup 4 7 8 11)
theorem t147492_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,7,8,11,4,6] [] [] t147492 = true := by
  decide +kernel
def t147491 : CertTree := (.conflictDup 3 5 5 8)
theorem t147491_ok : checkTreeNode 12 85 12 [2,1,0,11,9,5,7,8,0,4,6] [] [] t147491 = true := by
  decide +kernel
def t147490 : CertTree := (.conflictDup 1 3 5 7)
theorem t147490_ok : checkTreeNode 12 85 12 [2,1,11,0,9,5,7,8,0,4,6] [] [] t147490 = true := by
  decide +kernel
def t147489 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147489_ok : checkTreeNode 12 85 12 [2,1,0,0,9,5,7,8,0,4,6] [11] [] t147489 = true := by
  decide +kernel
def t147488 : CertTree := (.conflictDup 6 8 8 10)
theorem t147488_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,7,8,11,4,6] [] [] t147488 = true := by
  decide +kernel
def t147487 : CertTree := (.conflictDup 3 5 5 8)
theorem t147487_ok : checkTreeNode 12 85 12 [2,1,0,9,11,5,7,8,0,4,6] [] [] t147487 = true := by
  decide +kernel
def t147486 : CertTree := (.conflictDup 2 4 5 8)
theorem t147486_ok : checkTreeNode 12 85 12 [2,1,11,9,0,5,7,8,0,4,6] [] [] t147486 = true := by
  decide +kernel
def t147485 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147485_ok : checkTreeNode 12 85 12 [2,1,0,9,0,5,7,8,0,4,6] [11] [] t147485 = true := by
  decide +kernel
def t147484 : CertTree := (.advance 5 7 t179708)
theorem t147484_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,7,0,11,4,6] [] [] t147484 = true := by
  dsimp only [t147484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179708_ok]
  decide +kernel
def t147483 : CertTree := (.dual 10006 [(303,p 0x172d2816938b498524a3c718838c2),(152,p 0x172d2816938b498524a34618830c2),(303,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147483_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,7,11,0,4,6] [] [] t147483 = true := by
  decide +kernel
def t147482 : CertTree := (.conflictDup 1 3 5 7)
theorem t147482_ok : checkTreeNode 12 85 12 [2,1,11,9,8,5,7,0,0,4,6] [] [] t147482 = true := by
  decide +kernel
def t147481 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147481_ok : checkTreeNode 12 85 12 [2,1,0,9,8,5,7,0,0,4,6] [11] [] t147481 = true := by
  decide +kernel
def t147480 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t147480_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,11,9,4,6] [] [] t147480 = true := by
  decide +kernel
def t147479 : CertTree := (.conflictDup 3 5 8 11)
theorem t147479_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,7,0,9,4,6] [] [] t147479 = true := by
  decide +kernel
def t147478 : CertTree := (.conflictDup 2 4 8 11)
theorem t147478_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,7,0,9,4,6] [] [] t147478 = true := by
  decide +kernel
def t147477 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147477_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,0,9,4,6] [11] [] t147477 = true := by
  decide +kernel
def t147476 : CertTree := (.conflictDup 5 8 8 11)
theorem t147476_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,9,11,4,6] [] [] t147476 = true := by
  decide +kernel
def t147475 : CertTree := (.conflictDup 4 6 6 8)
theorem t147475_ok : checkTreeNode 12 85 12 [2,1,0,8,11,5,7,9,0,4,6] [] [] t147475 = true := by
  decide +kernel
def t147474 : CertTree := (.conflictDup 1 3 5 7)
theorem t147474_ok : checkTreeNode 12 85 12 [2,1,11,8,0,5,7,9,0,4,6] [] [] t147474 = true := by
  decide +kernel
def t147473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147473_ok : checkTreeNode 12 85 12 [2,1,0,8,0,5,7,9,0,4,6] [11] [] t147473 = true := by
  decide +kernel
def t147472 : CertTree := (.conflictDup 4 7 8 11)
theorem t147472_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,7,0,11,4,6] [] [] t147472 = true := by
  decide +kernel
def t147471 : CertTree := (.dual 10006 [(303,p 0x172d2816938b498524a3c718838c2),(152,p 0x172d2816938b498524a34618830c2),(303,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147471_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,7,11,0,4,6] [] [] t147471 = true := by
  decide +kernel
def t147470 : CertTree := (.conflictDup 1 3 5 7)
theorem t147470_ok : checkTreeNode 12 85 12 [2,1,11,8,9,5,7,0,0,4,6] [] [] t147470 = true := by
  decide +kernel
def t147469 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147469_ok : checkTreeNode 12 85 12 [2,1,0,8,9,5,7,0,0,4,6] [11] [] t147469 = true := by
  decide +kernel
def t147468 : CertTree := (.conflictDup 4 7 8 11)
theorem t147468_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,9,8,11,4,6] [] [] t147468 = true := by
  decide +kernel
def t147467 : CertTree := (.dual 10006 [(303,p 0x172d2816938b498524a3c718838c2),(152,p 0x172d2816938b498524a34618830c2),(303,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147467_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,9,8,0,4,6] [] [] t147467 = true := by
  decide +kernel
def t147466 : CertTree := (.conflictDup 0 3 5 7)
theorem t147466_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,9,8,0,4,6] [] [] t147466 = true := by
  decide +kernel
def t147465 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147465_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,9,8,0,4,6] [11] [] t147465 = true := by
  decide +kernel
def t147464 : CertTree := (.conflictDup 3 6 8 11)
theorem t147464_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,0,8,11,4,6] [] [] t147464 = true := by
  decide +kernel
def t147463 : CertTree := (.conflictDup 3 5 5 7)
theorem t147463_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,11,8,0,4,6] [] [] t147463 = true := by
  decide +kernel
def t147462 : CertTree := (.conflictDup 1 3 4 6)
theorem t147462_ok : checkTreeNode 12 85 12 [2,1,11,9,7,5,0,8,0,4,6] [] [] t147462 = true := by
  decide +kernel
def t147461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147461_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,0,8,0,4,6] [11] [] t147461 = true := by
  decide +kernel
def t147460 : CertTree := (.conflictDup 4 7 7 9)
theorem t147460_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,8,9,11,4,6] [] [] t147460 = true := by
  decide +kernel
def t147459 : CertTree := (.dual 10006 [(303,p 0x172d2816938b498524a3c718838c2),(152,p 0x172d2816938b498524a34618830c2),(303,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147459_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,8,9,0,4,6] [] [] t147459 = true := by
  decide +kernel
def t147458 : CertTree := (.conflictDup 1 3 4 6)
theorem t147458_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,8,9,0,4,6] [] [] t147458 = true := by
  decide +kernel
def t147457 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147457_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,8,9,0,4,6] [11] [] t147457 = true := by
  decide +kernel
def t147456 : CertTree := (.conflictDup 3 6 8 11)
theorem t147456_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,8,0,11,4,6] [] [] t147456 = true := by
  decide +kernel
def t147455 : CertTree := (.dual 12 [(1,p 0xb96940b49c524c34618830c2)] [])
theorem t147455_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,8,11,0,4,6] [] [] t147455 = true := by
  decide +kernel
def t147454 : CertTree := (.conflictDup 2 4 4 7)
theorem t147454_ok : checkTreeNode 12 85 12 [2,1,11,9,7,5,8,0,0,4,6] [] [] t147454 = true := by
  decide +kernel
def t147453 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147453_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,8,0,0,4,6] [11] [] t147453 = true := by
  decide +kernel
def t147452 : CertTree := (.conflictDup 3 6 7 9)
theorem t147452_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,0,11,9,4,6] [] [] t147452 = true := by
  decide +kernel
def t147451 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t147451_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,11,0,9,4,6] [] [] t147451 = true := by
  decide +kernel
def t147450 : CertTree := (.conflictDup 2 4 8 11)
theorem t147450_ok : checkTreeNode 12 85 12 [2,1,11,8,7,5,0,0,9,4,6] [] [] t147450 = true := by
  decide +kernel
def t147449 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t147449_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,0,0,9,4,6] [11] [] t147449 = true := by
  decide +kernel
def t147448 : CertTree := (.conflictDup 3 5 8 10)
theorem t147448_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,0,9,11,4,6] [] [] t147448 = true := by
  decide +kernel
def t147447 : CertTree := (.conflictDup 3 6 6 8)
theorem t147447_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,11,9,0,4,6] [] [] t147447 = true := by
  decide +kernel
def t147446 : CertTree := (.conflictDup 1 3 4 6)
theorem t147446_ok : checkTreeNode 12 85 12 [2,1,11,8,7,5,0,9,0,4,6] [] [] t147446 = true := by
  decide +kernel
def t147445 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147445_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,0,9,0,4,6] [11] [] t147445 = true := by
  decide +kernel
def t147444 : CertTree := (.conflictDup 4 7 8 11)
theorem t147444_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,9,0,11,4,6] [] [] t147444 = true := by
  decide +kernel
def t147443 : CertTree := (.conflictDup 3 6 6 8)
theorem t147443_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,9,11,0,4,6] [] [] t147443 = true := by
  decide +kernel
def t147442 : CertTree := (.conflictDup 0 3 5 7)
theorem t147442_ok : checkTreeNode 12 85 12 [2,1,11,8,7,5,9,0,0,4,6] [] [] t147442 = true := by
  decide +kernel
def t147441 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147441_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,9,0,0,4,6] [11] [] t147441 = true := by
  decide +kernel
def t147440 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t147440_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,9,11,8,4,6] [] [] t147440 = true := by
  decide +kernel
def t147439 : CertTree := (.conflictDup 3 5 8 11)
theorem t147439_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,9,0,8,4,6] [] [] t147439 = true := by
  decide +kernel
def t147438 : CertTree := (.conflictDup 2 4 8 11)
theorem t147438_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,9,0,8,4,6] [] [] t147438 = true := by
  decide +kernel
def t147437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147437_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,9,0,8,4,6] [11] [] t147437 = true := by
  decide +kernel
def t147436 : CertTree := (.advance 8 10 t179707)
theorem t147436_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,0,11,8,4,6] [] [] t147436 = true := by
  dsimp only [t147436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179707_ok]
  decide +kernel
def t147435 : CertTree := (.conflictDup 3 5 5 7)
theorem t147435_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,11,0,8,4,6] [] [] t147435 = true := by
  decide +kernel
def t147434 : CertTree := (.conflictDup 2 4 8 11)
theorem t147434_ok : checkTreeNode 12 85 12 [2,1,11,7,9,5,0,0,8,4,6] [] [] t147434 = true := by
  decide +kernel
def t147433 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t147433_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,0,0,8,4,6] [11] [] t147433 = true := by
  decide +kernel
def t147432 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t147432_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,9,8,11,4,6] [] [] t147432 = true := by
  decide +kernel
def t147431 : CertTree := (.branch false t179704 [(2,t179705),(8,t179706)])
theorem t147431_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,9,8,0,4,6] [] [] t147431 = true := by
  dsimp only [t147431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179704_ok,t179705_ok,t179706_ok]
  decide +kernel
def t147430 : CertTree := (.conflictDup 0 3 5 7)
theorem t147430_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,9,8,0,4,6] [] [] t147430 = true := by
  decide +kernel
def t147429 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147429_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,9,8,0,4,6] [11] [] t147429 = true := by
  decide +kernel
def t147428 : CertTree := (.conflictDup 3 6 8 11)
theorem t147428_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,0,8,11,4,6] [] [] t147428 = true := by
  decide +kernel
def t147427 : CertTree := (.conflictDup 3 5 5 7)
theorem t147427_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,11,8,0,4,6] [] [] t147427 = true := by
  decide +kernel
def t147426 : CertTree := (.conflictDup 0 3 4 6)
theorem t147426_ok : checkTreeNode 12 85 12 [2,1,11,7,9,5,0,8,0,4,6] [] [] t147426 = true := by
  decide +kernel
def t147425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147425_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,0,8,0,4,6] [11] [] t147425 = true := by
  decide +kernel
def t147424 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t147424_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,8,9,11,4,6] [] [] t147424 = true := by
  decide +kernel
def t147423 : CertTree := (.branch false t179701 [(2,t179702),(8,t179703)])
theorem t147423_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,8,9,0,4,6] [] [] t147423 = true := by
  dsimp only [t147423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179701_ok,t179702_ok,t179703_ok]
  decide +kernel
def t147422 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t147422_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,8,9,0,4,6] [] [] t147422 = true := by
  decide +kernel
def t147421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147421_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,8,9,0,4,6] [11] [] t147421 = true := by
  decide +kernel
def t147420 : CertTree := (.conflictDup 3 6 8 11)
theorem t147420_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,8,0,11,4,6] [] [] t147420 = true := by
  decide +kernel
def t147419 : CertTree := (.dual 12 [(1,p 0xb96940b49c524c34618830c2)] [])
theorem t147419_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,8,11,0,4,6] [] [] t147419 = true := by
  decide +kernel
def t147418 : CertTree := (.conflictDup 0 3 4 6)
theorem t147418_ok : checkTreeNode 12 85 12 [2,1,11,7,9,5,8,0,0,4,6] [] [] t147418 = true := by
  decide +kernel
def t147417 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147417_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,8,0,0,4,6] [11] [] t147417 = true := by
  decide +kernel
def t147416 : CertTree := (.conflictDup 3 5 8 10)
theorem t147416_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,0,9,11,4,6] [] [] t147416 = true := by
  decide +kernel
def t147415 : CertTree := (.conflictDup 3 6 6 8)
theorem t147415_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,11,9,0,4,6] [] [] t147415 = true := by
  decide +kernel
def t147414 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147414_ok : checkTreeNode 12 85 12 [2,1,11,7,8,5,0,9,0,4,6] [] [] t147414 = true := by
  decide +kernel
def t147413 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147413_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,0,9,0,4,6] [11] [] t147413 = true := by
  decide +kernel
def t147412 : CertTree := (.conflictDup 3 5 8 10)
theorem t147412_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,9,0,11,4,6] [] [] t147412 = true := by
  decide +kernel
def t147411 : CertTree := (.conflictDup 3 6 6 8)
theorem t147411_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,9,11,0,4,6] [] [] t147411 = true := by
  decide +kernel
def t147410 : CertTree := (.conflictDup 0 3 5 7)
theorem t147410_ok : checkTreeNode 12 85 12 [2,1,11,7,8,5,9,0,0,4,6] [] [] t147410 = true := by
  decide +kernel
def t147409 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147409_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,9,0,0,4,6] [11] [] t147409 = true := by
  decide +kernel
def t108141 : CertTree := (.advance 8 10 t147518)
theorem t108141_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,8,0,7,4,6] [] [] t108141 = true := by
  dsimp only [t108141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147518_ok]
  decide +kernel
def t108140 : CertTree := (.advance 8 10 t147517)
theorem t108140_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,0,7,4,6] [] [] t108140 = true := by
  dsimp only [t108140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147517_ok]
  decide +kernel
def t108139 : CertTree := (.branch false t147513 [(2,t147514),(3,t147515),(8,t147516)])
theorem t108139_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,8,7,0,4,6] [] [] t108139 = true := by
  dsimp only [t108139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147513_ok,t147514_ok,t147515_ok,t147516_ok]
  decide +kernel
def t108138 : CertTree := (.branch false t147509 [(2,t147510),(4,t147511),(8,t147512)])
theorem t108138_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,8,7,0,4,6] [] [] t108138 = true := by
  dsimp only [t108138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147509_ok,t147510_ok,t147511_ok,t147512_ok]
  decide +kernel
def t108137 : CertTree := (.branch false t147505 [(2,t147506),(3,t147507),(8,t147508)])
theorem t108137_ok : checkTreeNode 12 85 11 [2,1,0,0,8,5,9,7,0,4,6] [] [] t108137 = true := by
  dsimp only [t108137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147505_ok,t147506_ok,t147507_ok,t147508_ok]
  decide +kernel
def t108136 : CertTree := (.branch false t147501 [(2,t147502),(6,t147503),(8,t147504)])
theorem t108136_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,0,7,0,4,6] [] [] t108136 = true := by
  dsimp only [t108136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147501_ok,t147502_ok,t147503_ok,t147504_ok]
  decide +kernel
def t108135 : CertTree := (.branch false t147497 [(2,t147498),(4,t147499),(8,t147500)])
theorem t108135_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,7,0,4,6] [] [] t108135 = true := by
  dsimp only [t108135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147497_ok,t147498_ok,t147499_ok,t147500_ok]
  decide +kernel
def t108134 : CertTree := (.branch false t147493 [(2,t147494),(6,t147495),(8,t147496)])
theorem t108134_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,7,0,4,6] [] [] t108134 = true := by
  dsimp only [t108134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147493_ok,t147494_ok,t147495_ok,t147496_ok]
  decide +kernel
def t108133 : CertTree := (.branch false t147489 [(2,t147490),(3,t147491),(8,t147492)])
theorem t108133_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,7,8,0,4,6] [] [] t108133 = true := by
  dsimp only [t108133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147489_ok,t147490_ok,t147491_ok,t147492_ok]
  decide +kernel
def t108132 : CertTree := (.branch false t147485 [(2,t147486),(4,t147487),(8,t147488)])
theorem t108132_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,7,8,0,4,6] [] [] t108132 = true := by
  dsimp only [t108132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147485_ok,t147486_ok,t147487_ok,t147488_ok]
  decide +kernel
def t108131 : CertTree := (.branch false t147481 [(2,t147482),(7,t147483),(8,t147484)])
theorem t108131_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,7,0,0,4,6] [] [] t108131 = true := by
  dsimp only [t108131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147481_ok,t147482_ok,t147483_ok,t147484_ok]
  decide +kernel
def t108130 : CertTree := (.branch false t147477 [(2,t147478),(4,t147479),(7,t147480)])
theorem t108130_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,7,0,9,4,6] [] [] t108130 = true := by
  dsimp only [t108130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147477_ok,t147478_ok,t147479_ok,t147480_ok]
  decide +kernel
def t108129 : CertTree := (.branch false t147473 [(2,t147474),(4,t147475),(8,t147476)])
theorem t108129_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,7,9,0,4,6] [] [] t108129 = true := by
  dsimp only [t108129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147473_ok,t147474_ok,t147475_ok,t147476_ok]
  decide +kernel
def t108128 : CertTree := (.branch false t147469 [(2,t147470),(7,t147471),(8,t147472)])
theorem t108128_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,7,0,0,4,6] [] [] t108128 = true := by
  dsimp only [t108128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147469_ok,t147470_ok,t147471_ok,t147472_ok]
  decide +kernel
def t108127 : CertTree := (.branch false t147465 [(2,t147466),(3,t147467),(8,t147468)])
theorem t108127_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,9,8,0,4,6] [] [] t108127 = true := by
  dsimp only [t108127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147465_ok,t147466_ok,t147467_ok,t147468_ok]
  decide +kernel
def t108126 : CertTree := (.branch false t147461 [(2,t147462),(6,t147463),(8,t147464)])
theorem t108126_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,0,8,0,4,6] [] [] t108126 = true := by
  dsimp only [t108126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147461_ok,t147462_ok,t147463_ok,t147464_ok]
  decide +kernel
def t108125 : CertTree := (.branch false t147457 [(2,t147458),(3,t147459),(8,t147460)])
theorem t108125_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,8,9,0,4,6] [] [] t108125 = true := by
  dsimp only [t108125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147457_ok,t147458_ok,t147459_ok,t147460_ok]
  decide +kernel
def t108124 : CertTree := (.branch false t147453 [(2,t147454),(7,t147455),(8,t147456)])
theorem t108124_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,8,0,0,4,6] [] [] t108124 = true := by
  dsimp only [t108124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147453_ok,t147454_ok,t147455_ok,t147456_ok]
  decide +kernel
def t108123 : CertTree := (.branch false t147449 [(2,t147450),(6,t147451),(7,t147452)])
theorem t108123_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,0,0,9,4,6] [] [] t108123 = true := by
  dsimp only [t108123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147449_ok,t147450_ok,t147451_ok,t147452_ok]
  decide +kernel
def t108122 : CertTree := (.branch false t147445 [(2,t147446),(6,t147447),(8,t147448)])
theorem t108122_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,0,9,0,4,6] [] [] t108122 = true := by
  dsimp only [t108122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147445_ok,t147446_ok,t147447_ok,t147448_ok]
  decide +kernel
def t108121 : CertTree := (.branch false t147441 [(2,t147442),(7,t147443),(8,t147444)])
theorem t108121_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,9,0,0,4,6] [] [] t108121 = true := by
  dsimp only [t108121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147441_ok,t147442_ok,t147443_ok,t147444_ok]
  decide +kernel
def t108120 : CertTree := (.branch false t147437 [(2,t147438),(4,t147439),(7,t147440)])
theorem t108120_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,9,0,8,4,6] [] [] t108120 = true := by
  dsimp only [t108120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147437_ok,t147438_ok,t147439_ok,t147440_ok]
  decide +kernel
def t108119 : CertTree := (.branch false t147433 [(2,t147434),(6,t147435),(7,t147436)])
theorem t108119_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,0,0,8,4,6] [] [] t108119 = true := by
  dsimp only [t108119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147433_ok,t147434_ok,t147435_ok,t147436_ok]
  decide +kernel
def t108118 : CertTree := (.branch false t147429 [(2,t147430),(4,t147431),(8,t147432)])
theorem t108118_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,9,8,0,4,6] [] [] t108118 = true := by
  dsimp only [t108118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147429_ok,t147430_ok,t147431_ok,t147432_ok]
  decide +kernel
def t108117 : CertTree := (.branch false t147425 [(2,t147426),(6,t147427),(8,t147428)])
theorem t108117_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,0,8,0,4,6] [] [] t108117 = true := by
  dsimp only [t108117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147425_ok,t147426_ok,t147427_ok,t147428_ok]
  decide +kernel
def t108116 : CertTree := (.branch false t147421 [(2,t147422),(4,t147423),(8,t147424)])
theorem t108116_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,8,9,0,4,6] [] [] t108116 = true := by
  dsimp only [t108116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147421_ok,t147422_ok,t147423_ok,t147424_ok]
  decide +kernel
def t108115 : CertTree := (.branch false t147417 [(2,t147418),(7,t147419),(8,t147420)])
theorem t108115_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,8,0,0,4,6] [] [] t108115 = true := by
  dsimp only [t108115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147417_ok,t147418_ok,t147419_ok,t147420_ok]
  decide +kernel
def t108114 : CertTree := (.branch false t147413 [(2,t147414),(6,t147415),(8,t147416)])
theorem t108114_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,0,9,0,4,6] [] [] t108114 = true := by
  dsimp only [t108114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147413_ok,t147414_ok,t147415_ok,t147416_ok]
  decide +kernel
def t108113 : CertTree := (.branch false t147409 [(2,t147410),(7,t147411),(8,t147412)])
theorem t108113_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,9,0,0,4,6] [] [] t108113 = true := by
  dsimp only [t108113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147409_ok,t147410_ok,t147411_ok,t147412_ok]
  decide +kernel
def t70295 : CertTree := (.conflictDup 6 8 8 11)
theorem t70295_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,9,7,4,6] [] [] t70295 = true := by
  decide +kernel
def t70294 : CertTree := (.dual 10000 [(3333,p 0x12840b1c318818c2),(3334,p 0x84202108)] [])
theorem t70294_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,8,0,7,4,6] [] [] t70294 = true := by
  decide +kernel
def t70293 : CertTree := (.advance 9 11 t108141)
theorem t70293_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,8,0,7,4,6] [] [] t70293 = true := by
  dsimp only [t70293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108141_ok]
  decide +kernel
def t70292 : CertTree := (.conflictDup 1 3 9 11)
theorem t70292_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,8,0,7,4,6] [] [] t70292 = true := by
  decide +kernel
def t70291 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t70291_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,0,7,4,6] [9] [] t70291 = true := by
  decide +kernel
def t70290 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t70290_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,9,7,4,6] [] [] t70290 = true := by
  decide +kernel
def t70289 : CertTree := (.advance 9 11 t108140)
theorem t70289_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,0,7,4,6] [] [] t70289 = true := by
  dsimp only [t70289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108140_ok]
  decide +kernel
def t70288 : CertTree := (.conflictDup 3 5 8 11)
theorem t70288_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,0,7,4,6] [] [] t70288 = true := by
  decide +kernel
def t70287 : CertTree := (.conflictDup 1 3 9 11)
theorem t70287_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,0,7,4,6] [] [] t70287 = true := by
  decide +kernel
def t70286 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70286_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,0,7,4,6] [9] [] t70286 = true := by
  decide +kernel
def t70285 : CertTree := (.conflictDup 5 7 8 10)
theorem t70285_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,7,9,4,6] [] [] t70285 = true := by
  decide +kernel
def t70284 : CertTree := (.advance 9 11 t108139)
theorem t70284_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,8,7,0,4,6] [] [] t70284 = true := by
  dsimp only [t70284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108139_ok]
  decide +kernel
def t70283 : CertTree := (.advance 9 11 t108138)
theorem t70283_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,8,7,0,4,6] [] [] t70283 = true := by
  dsimp only [t70283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108138_ok]
  decide +kernel
def t70282 : CertTree := (.conflictDup 1 3 9 11)
theorem t70282_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,8,7,0,4,6] [] [] t70282 = true := by
  decide +kernel
def t70281 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t70281_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,8,7,0,4,6] [9] [] t70281 = true := by
  decide +kernel
def t70280 : CertTree := (.conflictDup 4 6 8 10)
theorem t70280_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,7,9,4,6] [] [] t70280 = true := by
  decide +kernel
def t70279 : CertTree := (.advance 9 11 t108137)
theorem t70279_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,9,7,0,4,6] [] [] t70279 = true := by
  dsimp only [t70279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108137_ok]
  decide +kernel
def t70278 : CertTree := (.advance 9 11 t108136)
theorem t70278_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,0,7,0,4,6] [] [] t70278 = true := by
  dsimp only [t70278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108136_ok]
  decide +kernel
def t70277 : CertTree := (.conflictDup 1 3 9 11)
theorem t70277_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,0,7,0,4,6] [] [] t70277 = true := by
  decide +kernel
def t70276 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70276_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,0,7,0,4,6] [9] [] t70276 = true := by
  decide +kernel
def t70275 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t70275_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,7,9,4,6] [] [] t70275 = true := by
  decide +kernel
def t70274 : CertTree := (.advance 9 11 t108135)
theorem t70274_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,7,0,4,6] [] [] t70274 = true := by
  dsimp only [t70274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108135_ok]
  decide +kernel
def t70273 : CertTree := (.advance 9 11 t108134)
theorem t70273_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,7,0,4,6] [] [] t70273 = true := by
  dsimp only [t70273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108134_ok]
  decide +kernel
def t70272 : CertTree := (.conflictDup 1 3 9 11)
theorem t70272_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,7,0,4,6] [] [] t70272 = true := by
  decide +kernel
def t70271 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70271_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,7,0,4,6] [9] [] t70271 = true := by
  decide +kernel
def t70270 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t70270_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,7,8,9,4,6] [] [] t70270 = true := by
  decide +kernel
def t70269 : CertTree := (.advance 9 11 t108133)
theorem t70269_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,7,8,0,4,6] [] [] t70269 = true := by
  dsimp only [t70269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108133_ok]
  decide +kernel
def t70268 : CertTree := (.advance 9 11 t108132)
theorem t70268_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,7,8,0,4,6] [] [] t70268 = true := by
  dsimp only [t70268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108132_ok]
  decide +kernel
def t70267 : CertTree := (.conflictDup 1 3 9 11)
theorem t70267_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,7,8,0,4,6] [] [] t70267 = true := by
  decide +kernel
def t70266 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t70266_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,7,8,0,4,6] [9] [] t70266 = true := by
  decide +kernel
def t70265 : CertTree := (.conflictDup 4 6 8 10)
theorem t70265_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,0,9,4,6] [] [] t70265 = true := by
  decide +kernel
def t70264 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t70264_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,9,0,4,6] [] [] t70264 = true := by
  decide +kernel
def t70263 : CertTree := (.advance 9 11 t108131)
theorem t70263_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,7,0,0,4,6] [] [] t70263 = true := by
  dsimp only [t70263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108131_ok]
  decide +kernel
def t70262 : CertTree := (.conflictDup 1 3 9 11)
theorem t70262_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,7,0,0,4,6] [] [] t70262 = true := by
  decide +kernel
def t70261 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70261_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,0,0,4,6] [9] [] t70261 = true := by
  decide +kernel
def t70260 : CertTree := (.advance 9 11 t108130)
theorem t70260_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,0,9,4,6] [] [] t70260 = true := by
  dsimp only [t70260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108130_ok]
  decide +kernel
def t70259 : CertTree := (.advance 9 11 t108129)
theorem t70259_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,9,0,4,6] [] [] t70259 = true := by
  dsimp only [t70259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108129_ok]
  decide +kernel
def t70258 : CertTree := (.advance 9 11 t108128)
theorem t70258_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,7,0,0,4,6] [] [] t70258 = true := by
  dsimp only [t70258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108128_ok]
  decide +kernel
def t70257 : CertTree := (.conflictDup 1 3 9 11)
theorem t70257_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,7,0,0,4,6] [] [] t70257 = true := by
  decide +kernel
def t70256 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70256_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,0,0,4,6] [9] [] t70256 = true := by
  decide +kernel
def t70255 : CertTree := (.dual 3 [(1,p 0x88e730d1c318818c2)] [])
theorem t70255_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,8,9,4,6] [] [] t70255 = true := by
  decide +kernel
def t70254 : CertTree := (.advance 9 11 t108127)
theorem t70254_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,9,8,0,4,6] [] [] t70254 = true := by
  dsimp only [t70254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108127_ok]
  decide +kernel
def t70253 : CertTree := (.advance 9 11 t108126)
theorem t70253_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,0,8,0,4,6] [] [] t70253 = true := by
  dsimp only [t70253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108126_ok]
  decide +kernel
def t70252 : CertTree := (.conflictDup 1 3 9 11)
theorem t70252_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,0,8,0,4,6] [] [] t70252 = true := by
  decide +kernel
def t70251 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70251_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,8,0,4,6] [9] [] t70251 = true := by
  decide +kernel
def t70250 : CertTree := (.conflictDup 5 7 8 10)
theorem t70250_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,0,9,4,6] [] [] t70250 = true := by
  decide +kernel
def t70249 : CertTree := (.advance 9 11 t108125)
theorem t70249_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,9,0,4,6] [] [] t70249 = true := by
  dsimp only [t70249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108125_ok]
  decide +kernel
def t70248 : CertTree := (.advance 9 11 t108124)
theorem t70248_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,8,0,0,4,6] [] [] t70248 = true := by
  dsimp only [t70248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108124_ok]
  decide +kernel
def t70247 : CertTree := (.conflictDup 1 3 9 11)
theorem t70247_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,8,0,0,4,6] [] [] t70247 = true := by
  decide +kernel
def t70246 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70246_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,0,0,4,6] [9] [] t70246 = true := by
  decide +kernel
def t70245 : CertTree := (.advance 9 11 t108123)
theorem t70245_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,0,9,4,6] [] [] t70245 = true := by
  dsimp only [t70245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108123_ok]
  decide +kernel
def t70244 : CertTree := (.advance 9 11 t108122)
theorem t70244_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,9,0,4,6] [] [] t70244 = true := by
  dsimp only [t70244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108122_ok]
  decide +kernel
def t70243 : CertTree := (.advance 9 11 t108121)
theorem t70243_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,9,0,0,4,6] [] [] t70243 = true := by
  dsimp only [t70243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108121_ok]
  decide +kernel
def t70242 : CertTree := (.conflictDup 1 3 9 11)
theorem t70242_ok : checkTreeNode 12 85 10 [2,1,9,8,7,5,0,0,0,4,6] [] [] t70242 = true := by
  decide +kernel
def t70241 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t70241_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,0,0,4,6] [9] [] t70241 = true := by
  decide +kernel
def t70240 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t70240_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,9,8,4,6] [] [] t70240 = true := by
  decide +kernel
def t70239 : CertTree := (.advance 9 11 t108120)
theorem t70239_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,0,8,4,6] [] [] t70239 = true := by
  dsimp only [t70239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108120_ok]
  decide +kernel
def t70238 : CertTree := (.advance 9 11 t108119)
theorem t70238_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,0,8,4,6] [] [] t70238 = true := by
  dsimp only [t70238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108119_ok]
  decide +kernel
def t70237 : CertTree := (.conflictDup 1 3 9 11)
theorem t70237_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,0,8,4,6] [] [] t70237 = true := by
  decide +kernel
def t70236 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70236_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,0,8,4,6] [9] [] t70236 = true := by
  decide +kernel
def t70235 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t70235_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,8,9,4,6] [] [] t70235 = true := by
  decide +kernel
def t70234 : CertTree := (.advance 9 11 t108118)
theorem t70234_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,8,0,4,6] [] [] t70234 = true := by
  dsimp only [t70234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108118_ok]
  decide +kernel
def t70233 : CertTree := (.advance 9 11 t108117)
theorem t70233_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,8,0,4,6] [] [] t70233 = true := by
  dsimp only [t70233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108117_ok]
  decide +kernel
def t70232 : CertTree := (.conflictDup 1 3 9 11)
theorem t70232_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,8,0,4,6] [] [] t70232 = true := by
  decide +kernel
def t70231 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70231_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,8,0,4,6] [9] [] t70231 = true := by
  decide +kernel
def t70230 : CertTree := (.conflictDup 5 7 8 10)
theorem t70230_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,0,9,4,6] [] [] t70230 = true := by
  decide +kernel
def t70229 : CertTree := (.advance 9 11 t108116)
theorem t70229_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,9,0,4,6] [] [] t70229 = true := by
  dsimp only [t70229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108116_ok]
  decide +kernel
def t70228 : CertTree := (.advance 9 11 t108115)
theorem t70228_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,8,0,0,4,6] [] [] t70228 = true := by
  dsimp only [t70228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108115_ok]
  decide +kernel
def t70227 : CertTree := (.conflictDup 1 3 9 11)
theorem t70227_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,8,0,0,4,6] [] [] t70227 = true := by
  decide +kernel
def t70226 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70226_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,0,0,4,6] [9] [] t70226 = true := by
  decide +kernel
def t70225 : CertTree := (.conflictDup 4 6 8 10)
theorem t70225_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,0,9,4,6] [] [] t70225 = true := by
  decide +kernel
def t70224 : CertTree := (.advance 9 11 t108114)
theorem t70224_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,9,0,4,6] [] [] t70224 = true := by
  dsimp only [t70224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108114_ok]
  decide +kernel
def t70223 : CertTree := (.advance 9 11 t108113)
theorem t70223_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,9,0,0,4,6] [] [] t70223 = true := by
  dsimp only [t70223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108113_ok]
  decide +kernel
def t70222 : CertTree := (.conflictDup 1 3 9 11)
theorem t70222_ok : checkTreeNode 12 85 10 [2,1,9,7,8,5,0,0,0,4,6] [] [] t70222 = true := by
  decide +kernel
def t70221 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t70221_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,0,0,4,6] [9] [] t70221 = true := by
  decide +kernel
def t37695 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37695_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,8,7,4,6] [] [] t37695 = true := by
  decide +kernel
def t37694 : CertTree := (.branch false t70291 [(2,t70292),(3,t70293),(4,t70294),(7,t70295)])
theorem t37694_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,0,7,4,6] [] [] t37694 = true := by
  dsimp only [t37694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70291_ok,t70292_ok,t70293_ok,t70294_ok,t70295_ok]
  decide +kernel
def t37693 : CertTree := (.dual 10000 [(1111,p 0x2a88e730d1c318818c2),(1111,p 0x2678e730b1c318818c2),(1111,p 0x2278e730b1c318818c2),(2223,p 0x44739c2108)] [])
theorem t37693_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,0,7,4,6] [] [] t37693 = true := by
  decide +kernel
def t37692 : CertTree := (.branch false t70286 [(2,t70287),(4,t70288),(6,t70289),(7,t70290)])
theorem t37692_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,0,7,4,6] [] [] t37692 = true := by
  dsimp only [t37692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70286_ok,t70287_ok,t70288_ok,t70289_ok,t70290_ok]
  decide +kernel
def t37691 : CertTree := (.conflictDup 0 3 8 10)
theorem t37691_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,0,7,4,6] [] [] t37691 = true := by
  decide +kernel
def t37690 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37690_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,0,7,4,6] [8] [] t37690 = true := by
  decide +kernel
def t37689 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37689_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,7,8,4,6] [] [] t37689 = true := by
  decide +kernel
def t37688 : CertTree := (.branch false t70281 [(2,t70282),(3,t70283),(4,t70284),(8,t70285)])
theorem t37688_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,7,0,4,6] [] [] t37688 = true := by
  dsimp only [t37688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70281_ok,t70282_ok,t70283_ok,t70284_ok,t70285_ok]
  decide +kernel
def t37687 : CertTree := (.branch false t70276 [(2,t70277),(3,t70278),(6,t70279),(8,t70280)])
theorem t37687_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,7,0,4,6] [] [] t37687 = true := by
  dsimp only [t37687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70276_ok,t70277_ok,t70278_ok,t70279_ok,t70280_ok]
  decide +kernel
def t37686 : CertTree := (.branch false t70271 [(2,t70272),(4,t70273),(6,t70274),(8,t70275)])
theorem t37686_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,7,0,4,6] [] [] t37686 = true := by
  dsimp only [t37686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70271_ok,t70272_ok,t70273_ok,t70274_ok,t70275_ok]
  decide +kernel
def t37685 : CertTree := (.dual 8 [(1,p 0xb94941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x4a521ce71a2108),(1,p 0x1ce7162108)] [])
theorem t37685_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,7,0,4,6] [] [] t37685 = true := by
  decide +kernel
def t37684 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37684_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,7,0,4,6] [8] [] t37684 = true := by
  decide +kernel
def t37683 : CertTree := (.conflictDup 5 7 8 10)
theorem t37683_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,0,8,4,6] [] [] t37683 = true := by
  decide +kernel
def t37682 : CertTree := (.branch false t70266 [(2,t70267),(3,t70268),(4,t70269),(8,t70270)])
theorem t37682_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,8,0,4,6] [] [] t37682 = true := by
  dsimp only [t37682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70266_ok,t70267_ok,t70268_ok,t70269_ok,t70270_ok]
  decide +kernel
def t37681 : CertTree := (.branch false t70261 [(2,t70262),(3,t70263),(7,t70264),(8,t70265)])
theorem t37681_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,7,0,0,4,6] [] [] t37681 = true := by
  dsimp only [t37681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70261_ok,t70262_ok,t70263_ok,t70264_ok,t70265_ok]
  decide +kernel
def t37680 : CertTree := (.branch false t70256 [(2,t70257),(4,t70258),(7,t70259),(8,t70260)])
theorem t37680_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,7,0,0,4,6] [] [] t37680 = true := by
  dsimp only [t37680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70256_ok,t70257_ok,t70258_ok,t70259_ok,t70260_ok]
  decide +kernel
def t37679 : CertTree := (.dual 10001 [(1667,p 0xaa6420e2106162108),(3333,p 0x132108162108),(1667,p 0x2529162108),(3333,p 0x162108)] [])
theorem t37679_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,7,0,0,4,6] [] [] t37679 = true := by
  decide +kernel
def t37678 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t37678_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,0,0,4,6] [8] [] t37678 = true := by
  decide +kernel
def t37677 : CertTree := (.conflictDup 4 6 8 10)
theorem t37677_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,0,8,4,6] [] [] t37677 = true := by
  decide +kernel
def t37676 : CertTree := (.branch false t70251 [(2,t70252),(3,t70253),(6,t70254),(8,t70255)])
theorem t37676_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,8,0,4,6] [] [] t37676 = true := by
  dsimp only [t37676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70251_ok,t70252_ok,t70253_ok,t70254_ok,t70255_ok]
  decide +kernel
def t37675 : CertTree := (.branch false t70246 [(2,t70247),(3,t70248),(7,t70249),(8,t70250)])
theorem t37675_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,8,0,0,4,6] [] [] t37675 = true := by
  dsimp only [t37675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70246_ok,t70247_ok,t70248_ok,t70249_ok,t70250_ok]
  decide +kernel
def t37674 : CertTree := (.branch false t70241 [(2,t70242),(6,t70243),(7,t70244),(8,t70245)])
theorem t37674_ok : checkTreeNode 12 85 9 [2,1,0,8,7,5,0,0,0,4,6] [] [] t37674 = true := by
  dsimp only [t37674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70241_ok,t70242_ok,t70243_ok,t70244_ok,t70245_ok]
  decide +kernel
def t37673 : CertTree := (.dual 10000 [(526,p 0xbaa890730739468c41862083102),(3685,p 0x5513c73982108)] [])
theorem t37673_ok : checkTreeNode 12 85 9 [2,1,8,0,7,5,0,0,0,4,6] [] [] t37673 = true := by
  decide +kernel
def t37672 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t37672_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,0,0,4,6] [8] [] t37672 = true := by
  decide +kernel
def t37671 : CertTree := (.branch false t70236 [(2,t70237),(4,t70238),(6,t70239),(7,t70240)])
theorem t37671_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,0,8,4,6] [] [] t37671 = true := by
  dsimp only [t37671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70236_ok,t70237_ok,t70238_ok,t70239_ok,t70240_ok]
  decide +kernel
def t37670 : CertTree := (.branch false t70231 [(2,t70232),(4,t70233),(6,t70234),(8,t70235)])
theorem t37670_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,8,0,4,6] [] [] t37670 = true := by
  dsimp only [t37670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70231_ok,t70232_ok,t70233_ok,t70234_ok,t70235_ok]
  decide +kernel
def t37669 : CertTree := (.branch false t70226 [(2,t70227),(4,t70228),(7,t70229),(8,t70230)])
theorem t37669_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,8,0,0,4,6] [] [] t37669 = true := by
  dsimp only [t37669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70226_ok,t70227_ok,t70228_ok,t70229_ok,t70230_ok]
  decide +kernel
def t37668 : CertTree := (.branch false t70221 [(2,t70222),(6,t70223),(7,t70224),(8,t70225)])
theorem t37668_ok : checkTreeNode 12 85 9 [2,1,0,7,8,5,0,0,0,4,6] [] [] t37668 = true := by
  dsimp only [t37668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70221_ok,t70222_ok,t70223_ok,t70224_ok,t70225_ok]
  decide +kernel
def t37667 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t37667_ok : checkTreeNode 12 85 9 [2,1,8,7,0,5,0,0,0,4,6] [] [] t37667 = true := by
  decide +kernel
def t37666 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37666_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,0,0,4,6] [8] [] t37666 = true := by
  decide +kernel
def t18972 : CertTree := (.conflictDup 5 7 9 11)
theorem t18972_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,0,0,4,7] [] [] t18972 = true := by
  decide +kernel
def t18971 : CertTree := (.conflictDup 5 7 8 10)
theorem t18971_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,0,7,4,0] [] [] t18971 = true := by
  decide +kernel
def t18970 : CertTree := (.dual 10003 [(455,p 0x2e5ad45cb4a0524e44d2c518820c2),(454,p 0x2e5ad45cb4a04a4e44d2c518820c2),(455,p 0x2e5ad45cb4a04a4e44d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18970_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,7,0,4,0] [] [] t18970 = true := by
  decide +kernel
def t18969 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e2d0616829144718838c2),(639,p 0x5cb5a8bae5a0e210610828f2c518828c2),(851,p 0x172d6a2e890838b1c318818c2),(106,p 0x5cb5a84a52),(3298,p 0x5ad6)] [])
theorem t18969_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,5,0,0,4,0] [] [] t18969 = true := by
  decide +kernel
def t18968 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e21061e39482c518820c2),(4,p 0x5ad6)] [])
theorem t18968_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,5,0,0,4,0] [] [] t18968 = true := by
  decide +kernel
def t18967 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e25062278c41852082902),(1,p 0x5cb5a8bae4a0e21061e68a41842082102),(2,p 0x5cb5a8bae420e21061e68841842082102),(3,p 0x2e5ad45d121071a2908),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t18967_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,5,0,0,4,0] [] [] t18967 = true := by
  decide +kernel
def t18966 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t18966_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,0,0,4,0] [7] [] t18966 = true := by
  decide +kernel
def t18965 : CertTree := (.branch false t37690 [(2,t37691),(3,t37692),(4,t37693),(6,t37694),(7,t37695)])
theorem t18965_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,7,4,6] [] [] t18965 = true := by
  dsimp only [t18965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37690_ok,t37691_ok,t37692_ok,t37693_ok,t37694_ok,t37695_ok]
  decide +kernel
def t18964 : CertTree := (.branch false t37684 [(2,t37685),(3,t37686),(4,t37687),(6,t37688),(8,t37689)])
theorem t18964_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,7,0,4,6] [] [] t18964 = true := by
  dsimp only [t18964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37684_ok,t37685_ok,t37686_ok,t37687_ok,t37688_ok,t37689_ok]
  decide +kernel
def t18963 : CertTree := (.branch false t37678 [(2,t37679),(3,t37680),(4,t37681),(7,t37682),(8,t37683)])
theorem t18963_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,7,0,0,4,6] [] [] t18963 = true := by
  dsimp only [t18963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37678_ok,t37679_ok,t37680_ok,t37681_ok,t37682_ok,t37683_ok]
  decide +kernel
def t18962 : CertTree := (.branch false t37672 [(2,t37673),(3,t37674),(6,t37675),(7,t37676),(8,t37677)])
theorem t18962_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,0,0,0,4,6] [] [] t18962 = true := by
  dsimp only [t18962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37672_ok,t37673_ok,t37674_ok,t37675_ok,t37676_ok,t37677_ok]
  decide +kernel
def t18961 : CertTree := (.branch false t37666 [(2,t37667),(4,t37668),(6,t37669),(7,t37670),(8,t37671)])
theorem t18961_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,0,0,0,4,6] [] [] t18961 = true := by
  dsimp only [t18961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37666_ok,t37667_ok,t37668_ok,t37669_ok,t37670_ok,t37671_ok]
  decide +kernel
def t18960 : CertTree := (.conflictDup 0 3 9 11)
theorem t18960_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,0,0,0,4,6] [] [] t18960 = true := by
  decide +kernel
def t18959 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t18959_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,0,4,6] [7] [] t18959 = true := by
  decide +kernel
def t8825 : CertTree := (.dual 9999 [(476,p 0xb96b5172d2816939544f2c518828c2),(476,p 0xb96b5172d2816939344f2c518828c2),(477,p 0xb96b50f2c91c318818c2)] [])
theorem t8825_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,6,0,4,0] [] [] t8825 = true := by
  decide +kernel
def t8824 : CertTree := (.branch false t18966 [(2,t18967),(3,t18968),(4,t18969),(7,t18970),(8,t18971),(10,t18972)])
theorem t8824_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,5,0,0,4,0] [] [] t8824 = true := by
  dsimp only [t8824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18966_ok,t18967_ok,t18968_ok,t18969_ok,t18970_ok,t18971_ok,t18972_ok]
  decide +kernel
def t8823 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t8823_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,5,0,0,4,0] [] [] t8823 = true := by
  decide +kernel
def t8822 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t8822_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,5,0,0,4,0] [] [] t8822 = true := by
  decide +kernel
def t8821 : CertTree := (.dual 10000 [(64,p 0xb96b5175c941c89e68c41852082902),(1019,p 0xb96b5175c941c89e68a41842082102),(63,p 0xb96b5174c941c89e68a41842082102),(128,p 0xb96b5174c841c89e58841842082102),(382,p 0xb96b51744841c79a2908),(382,p 0x2e5ad44c842069a2108),(64,p 0x16b59321081a314a),(382,p 0x5ad621081a294a),(2739,p 0x5ad6)] [])
theorem t8821_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,5,0,0,4,0] [] [] t8821 = true := by
  decide +kernel
def t8820 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t8820_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,0,4,0] [6] [] t8820 = true := by
  decide +kernel
def t8819 : CertTree := (.branch false t18959 [(2,t18960),(3,t18961),(4,t18962),(6,t18963),(7,t18964),(8,t18965)])
theorem t8819_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,0,4,6] [] [] t8819 = true := by
  dsimp only [t8819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18959_ok,t18960_ok,t18961_ok,t18962_ok,t18963_ok,t18964_ok,t18965_ok]
  decide +kernel
end Pure12L85
