import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6290 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step6291 : Forces 15 137 11 [1,3,10,0,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884206962108)] ?_
  decide +kernel

theorem step14656 : Forces 15 137 12 [1,3,0,10,0,0,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14657 : Forces 15 137 12 [1,3,11,10,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step14658 : Forces 15 137 12 [1,3,0,10,11,0,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step25968 : Forces 15 137 13 [1,3,0,10,0,11,8,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25969 : Forces 15 137 13 [1,3,12,10,0,11,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step25970 : Forces 15 137 13 [1,3,0,10,12,11,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25971 : Forces 15 137 13 [1,3,0,10,0,11,8,12,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25972 : Forces 15 137 13 [1,3,0,10,0,11,8,0,9,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25973 : Forces 15 137 13 [1,3,0,10,0,11,8,0,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14659 : Forces 15 137 12 [1,3,0,10,0,11,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25969⟩, True.intro⟩, step25970⟩, True.intro⟩, True.intro⟩, step25971⟩, True.intro⟩, True.intro⟩, step25972⟩, step25973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14660 : Forces 15 137 12 [1,3,0,10,0,0,8,11,9,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0x75d396a18b48b5a0aa239482c518828c2),(2,p 0x3ae9ab50b5a4aa239482c518828c2),(3,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step14661 : Forces 15 137 12 [1,3,0,10,0,0,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step25974 : Forces 15 137 13 [1,3,0,10,0,0,8,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25975 : Forces 15 137 13 [1,3,12,10,0,0,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33549 : Forces 15 137 14 [1,3,0,10,12,0,8,0,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33550 : Forces 15 137 14 [1,3,13,10,12,0,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step37654 : Forces 15 137 15 [1,3,0,10,12,13,8,0,9,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37655 : Forces 15 137 15 [1,3,14,10,12,13,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37656 : Forces 15 137 15 [1,3,0,10,12,13,8,14,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37657 : Forces 15 137 15 [1,3,0,10,12,13,8,0,9,6,14,11,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step33551 : Forces 15 137 14 [1,3,0,10,12,13,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37656⟩, True.intro⟩, True.intro⟩, step37657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33552 : Forces 15 137 14 [1,3,0,10,12,0,8,13,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step33553 : Forces 15 137 14 [1,3,0,10,12,0,8,0,9,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25976 : Forces 15 137 13 [1,3,0,10,12,0,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33550⟩, True.intro⟩, True.intro⟩, step33551⟩, True.intro⟩, step33552⟩, True.intro⟩, True.intro⟩, step33553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33554 : Forces 15 137 14 [1,3,0,10,0,12,8,0,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33555 : Forces 15 137 14 [1,3,13,10,0,12,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step37658 : Forces 15 137 15 [1,3,0,10,13,12,8,0,9,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37659 : Forces 15 137 15 [1,3,14,10,13,12,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37660 : Forces 15 137 15 [1,3,0,10,13,12,8,14,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step37661 : Forces 15 137 15 [1,3,0,10,13,12,8,0,9,6,14,11,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step33556 : Forces 15 137 14 [1,3,0,10,13,12,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37660⟩, True.intro⟩, True.intro⟩, step37661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37662 : Forces 15 137 15 [1,3,0,10,0,12,8,13,9,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37663 : Forces 15 137 15 [1,3,14,10,0,12,8,13,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37664 : Forces 15 137 15 [1,3,0,10,14,12,8,13,9,6,0,11,5,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step37665 : Forces 15 137 15 [1,3,0,10,0,12,8,13,9,6,14,11,5,2] [] Required := by
  refine collision 6 9 10 13 30 ?_
  decide +kernel

theorem step33557 : Forces 15 137 14 [1,3,0,10,0,12,8,13,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37663⟩, True.intro⟩, step37664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33558 : Forces 15 137 14 [1,3,0,10,0,12,8,0,9,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25977 : Forces 15 137 13 [1,3,0,10,0,12,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33555⟩, True.intro⟩, step33556⟩, True.intro⟩, True.intro⟩, step33557⟩, True.intro⟩, True.intro⟩, step33558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25978 : Forces 15 137 13 [1,3,0,10,0,0,8,12,9,6,0,11,5,2] [] Required := by
  refine priced 10000 [(571,p 0x1d396a18b48b5a0aa2394834518828c2),(286,p 0x1d396a18b48b5a0aa239482c518828c2),(286,p 0x5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step25979 : Forces 15 137 13 [1,3,0,10,0,0,8,0,9,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14662 : Forces 15 137 12 [1,3,0,10,0,0,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25975⟩, True.intro⟩, step25976⟩, step25977⟩, True.intro⟩, step25978⟩, True.intro⟩, True.intro⟩, step25979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6292 : Forces 15 137 11 [1,3,0,10,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14657⟩, True.intro⟩, step14658⟩, step14659⟩, True.intro⟩, step14660⟩, True.intro⟩, True.intro⟩, step14661⟩, step14662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14663 : Forces 15 137 12 [1,3,0,0,10,0,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14664 : Forces 15 137 12 [1,3,11,0,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step14665 : Forces 15 137 12 [1,3,0,11,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step14666 : Forces 15 137 12 [1,3,0,0,10,11,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14667 : Forces 15 137 12 [1,3,0,0,10,0,8,11,9,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0a90628f2c518828c2),(1,p 0x1d5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step14668 : Forces 15 137 12 [1,3,0,0,10,0,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step25980 : Forces 15 137 13 [1,3,0,0,10,0,8,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25981 : Forces 15 137 13 [1,3,12,0,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25982 : Forces 15 137 13 [1,3,0,12,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25983 : Forces 15 137 13 [1,3,0,0,10,12,8,0,9,6,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25984 : Forces 15 137 13 [1,3,0,0,10,0,8,12,9,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a18b48b5a0a90628f2c518828c2),(1,p 0x5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step25985 : Forces 15 137 13 [1,3,0,0,10,0,8,0,9,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14669 : Forces 15 137 12 [1,3,0,0,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25981⟩, step25982⟩, True.intro⟩, step25983⟩, True.intro⟩, step25984⟩, True.intro⟩, True.intro⟩, step25985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6293 : Forces 15 137 11 [1,3,0,0,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14664⟩, step14665⟩, True.intro⟩, step14666⟩, True.intro⟩, step14667⟩, True.intro⟩, True.intro⟩, step14668⟩, step14669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14670 : Forces 15 137 12 [1,3,0,0,0,10,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step14671 : Forces 15 137 12 [1,3,11,0,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step25986 : Forces 15 137 13 [1,3,0,11,0,10,8,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25987 : Forces 15 137 13 [1,3,12,11,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step25988 : Forces 15 137 13 [1,3,0,11,12,10,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25989 : Forces 15 137 13 [1,3,0,11,0,10,8,12,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25990 : Forces 15 137 13 [1,3,0,11,0,10,8,0,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step33559 : Forces 15 137 14 [1,3,0,11,0,10,8,0,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33560 : Forces 15 137 14 [1,3,13,11,0,10,8,0,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33561 : Forces 15 137 14 [1,3,0,11,13,10,8,0,9,6,0,12,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step33562 : Forces 15 137 14 [1,3,0,11,0,10,8,13,9,6,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d22d682239482c518828c2),(417,p 0x172d6a1e294824418820c2)] ?_
  decide +kernel

theorem step33563 : Forces 15 137 14 [1,3,0,11,0,10,8,0,9,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25991 : Forces 15 137 13 [1,3,0,11,0,10,8,0,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33560⟩, True.intro⟩, step33561⟩, True.intro⟩, True.intro⟩, step33562⟩, True.intro⟩, True.intro⟩, step33563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14672 : Forces 15 137 12 [1,3,0,11,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25987⟩, True.intro⟩, step25988⟩, True.intro⟩, True.intro⟩, step25989⟩, True.intro⟩, True.intro⟩, step25990⟩, step25991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14673 : Forces 15 137 12 [1,3,0,0,11,10,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14674 : Forces 15 137 12 [1,3,0,0,0,10,8,11,9,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step14675 : Forces 15 137 12 [1,3,0,0,0,10,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step14676 : Forces 15 137 12 [1,3,0,0,0,10,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6294 : Forces 15 137 11 [1,3,0,0,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14671⟩, step14672⟩, step14673⟩, True.intro⟩, True.intro⟩, step14674⟩, True.intro⟩, True.intro⟩, step14675⟩, step14676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6295 : Forces 15 137 11 [1,3,0,0,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step6296 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,6,10,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step6297 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2604 : Forces 15 137 10 [1,3,0,0,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6291⟩, step6292⟩, step6293⟩, step6294⟩, True.intro⟩, step6295⟩, True.intro⟩, True.intro⟩, step6296⟩, step6297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2605 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a32b94839344f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

end Pure15L137
