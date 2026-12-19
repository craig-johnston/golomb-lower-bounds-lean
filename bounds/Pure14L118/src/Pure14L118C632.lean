import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35063 : Forces 14 118 11 [1,4,0,9,0,0,3,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35064 : Forces 14 118 11 [1,4,10,9,0,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step35065 : Forces 14 118 11 [1,4,0,9,10,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66778 : Forces 14 118 12 [1,4,0,9,0,10,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step66779 : Forces 14 118 12 [1,4,11,9,0,10,3,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step66780 : Forces 14 118 12 [1,4,0,9,11,10,3,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step66781 : Forces 14 118 12 [1,4,0,9,0,10,3,11,7,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cb524529029472239482c418820c2),(2,p 0xdb65a9229481e394824418820c2),(1,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66782 : Forces 14 118 12 [1,4,0,9,0,10,3,0,7,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step113414 : Forces 14 118 13 [1,4,0,9,0,10,3,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113415 : Forces 14 118 13 [1,4,12,9,0,10,3,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step168299 : Forces 14 118 15 [1,4,0,9,12,10,3,0,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168300 : Forces 14 118 15 [1,4,14,9,12,10,3,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168301 : Forces 14 118 15 [1,4,0,9,12,10,3,14,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step168302 : Forces 14 118 15 [1,4,0,9,12,10,3,0,7,14,11,6,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step150591 : Forces 14 118 14 [1,4,0,9,12,10,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step168299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168301⟩, True.intro⟩, step168302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113416 : Forces 14 118 13 [1,4,0,9,12,10,3,0,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step150591
  decide +kernel

theorem step113417 : Forces 14 118 13 [1,4,0,9,0,10,3,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step113418 : Forces 14 118 13 [1,4,0,9,0,10,3,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step66783 : Forces 14 118 12 [1,4,0,9,0,10,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step113414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113415⟩, True.intro⟩, step113416⟩, True.intro⟩, True.intro⟩, step113417⟩, True.intro⟩, step113418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35066 : Forces 14 118 11 [1,4,0,9,0,10,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66779⟩, True.intro⟩, step66780⟩, True.intro⟩, True.intro⟩, step66781⟩, True.intro⟩, step66782⟩, step66783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66784 : Forces 14 118 12 [1,4,0,9,0,0,3,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step66785 : Forces 14 118 12 [1,4,11,9,0,0,3,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step66786 : Forces 14 118 12 [1,4,0,9,11,0,3,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step66787 : Forces 14 118 12 [1,4,0,9,0,11,3,10,7,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cb524529029472239482c418820c2),(2,p 0xdb65a9229481e394824418820c2),(1,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66788 : Forces 14 118 12 [1,4,0,9,0,0,3,10,7,11,0,6,2] [] Required := by
  refine priced 10001 [(248,p 0x366ad4356916b40b59c9a239482c518828c2),(346,p 0xd9ab50b5a49a239482c518828c2),(50,p 0xd9ab50b5a499e39482c518828c2),(346,p 0xd9ab50b5a499e39482c418820c2),(297,p 0xd9ab50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66789 : Forces 14 118 12 [1,4,0,9,0,0,3,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step35067 : Forces 14 118 11 [1,4,0,9,0,0,3,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66785⟩, True.intro⟩, step66786⟩, step66787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66788⟩, step66789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35068 : Forces 14 118 11 [1,4,0,9,0,0,3,0,7,10,0,6,2] [] Required := by
  refine priced 10002 [(347,p 0x6cd5a86ad254a41caa239482c518828c2),(625,p 0x6cd5a86ad254a41c99e39482c518828c2),(139,p 0x6cd5a85ad254a41c99e314824418820c2),(70,p 0x365ad454941c89a294824418820c2)] ?_
  decide +kernel

theorem step66790 : Forces 14 118 12 [1,4,0,9,0,0,3,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66791 : Forces 14 118 12 [1,4,11,9,0,0,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step113419 : Forces 14 118 13 [1,4,0,9,11,0,3,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113420 : Forces 14 118 13 [1,4,12,9,11,0,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150592 : Forces 14 118 14 [1,4,0,9,11,12,3,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150593 : Forces 14 118 14 [1,4,13,9,11,12,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150594 : Forces 14 118 14 [1,4,0,9,11,12,3,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150595 : Forces 14 118 14 [1,4,0,9,11,12,3,0,7,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step113421 : Forces 14 118 13 [1,4,0,9,11,12,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150594⟩, True.intro⟩, step150595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150596 : Forces 14 118 14 [1,4,0,9,11,0,3,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150597 : Forces 14 118 14 [1,4,13,9,11,0,3,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150598 : Forces 14 118 14 [1,4,0,9,11,13,3,12,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150599 : Forces 14 118 14 [1,4,0,9,11,0,3,12,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step113422 : Forces 14 118 13 [1,4,0,9,11,0,3,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150597⟩, True.intro⟩, True.intro⟩, step150598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113423 : Forces 14 118 13 [1,4,0,9,11,0,3,0,7,12,10,6,2] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step66792 : Forces 14 118 12 [1,4,0,9,11,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step113419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113420⟩, True.intro⟩, True.intro⟩, step113421⟩, True.intro⟩, step113422⟩, True.intro⟩, step113423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113424 : Forces 14 118 13 [1,4,0,9,0,11,3,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113425 : Forces 14 118 13 [1,4,12,9,0,11,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150600 : Forces 14 118 14 [1,4,0,9,12,11,3,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150601 : Forces 14 118 14 [1,4,13,9,12,11,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150602 : Forces 14 118 14 [1,4,0,9,12,11,3,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150603 : Forces 14 118 14 [1,4,0,9,12,11,3,0,7,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step113426 : Forces 14 118 13 [1,4,0,9,12,11,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150602⟩, True.intro⟩, step150603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150604 : Forces 14 118 14 [1,4,0,9,0,11,3,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150605 : Forces 14 118 14 [1,4,13,9,0,11,3,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150606 : Forces 14 118 14 [1,4,0,9,13,11,3,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step150607 : Forces 14 118 14 [1,4,0,9,0,11,3,12,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step113427 : Forces 14 118 13 [1,4,0,9,0,11,3,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150605⟩, True.intro⟩, step150606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113428 : Forces 14 118 13 [1,4,0,9,0,11,3,0,7,12,10,6,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e250622394824418820c2),(555,p 0x2a4a0e21061e394824418820c2),(556,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step66793 : Forces 14 118 12 [1,4,0,9,0,11,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step113424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113425⟩, True.intro⟩, step113426⟩, True.intro⟩, True.intro⟩, step113427⟩, True.intro⟩, step113428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66794 : Forces 14 118 12 [1,4,0,9,0,0,3,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step66795 : Forces 14 118 12 [1,4,0,9,0,0,3,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step35069 : Forces 14 118 11 [1,4,0,9,0,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step66790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66791⟩, True.intro⟩, step66792⟩, step66793⟩, True.intro⟩, step66794⟩, True.intro⟩, step66795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18616 : Forces 14 118 10 [1,4,0,9,0,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step35063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35064⟩, True.intro⟩, step35065⟩, step35066⟩, True.intro⟩, step35067⟩, True.intro⟩, step35068⟩, step35069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35070 : Forces 14 118 11 [1,4,0,0,9,0,3,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66796 : Forces 14 118 12 [1,4,10,0,9,0,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66797 : Forces 14 118 12 [1,4,10,11,9,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step66798 : Forces 14 118 12 [1,4,10,0,9,11,3,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66799 : Forces 14 118 12 [1,4,10,0,9,0,3,11,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step113429 : Forces 14 118 13 [1,4,10,0,9,0,3,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113430 : Forces 14 118 13 [1,4,10,12,9,0,3,0,7,11,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step113431 : Forces 14 118 13 [1,4,10,0,9,12,3,0,7,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113432 : Forces 14 118 13 [1,4,10,0,9,0,3,12,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113433 : Forces 14 118 13 [1,4,10,0,9,0,3,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step66800 : Forces 14 118 12 [1,4,10,0,9,0,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step113429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113430⟩, True.intro⟩, step113431⟩, True.intro⟩, step113432⟩, True.intro⟩, True.intro⟩, step113433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113434 : Forces 14 118 13 [1,4,10,0,9,0,3,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113435 : Forces 14 118 13 [1,4,10,12,9,0,3,0,7,0,11,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113436 : Forces 14 118 13 [1,4,10,0,9,12,3,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113437 : Forces 14 118 13 [1,4,10,0,9,0,3,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step113438 : Forces 14 118 13 [1,4,10,0,9,0,3,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step66801 : Forces 14 118 12 [1,4,10,0,9,0,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step113434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113435⟩, True.intro⟩, step113436⟩, True.intro⟩, step113437⟩, True.intro⟩, step113438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35071 : Forces 14 118 11 [1,4,10,0,9,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66797⟩, True.intro⟩, step66798⟩, True.intro⟩, step66799⟩, True.intro⟩, step66800⟩, step66801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35072 : Forces 14 118 11 [1,4,0,10,9,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66802 : Forces 14 118 12 [1,4,0,0,9,10,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step113439 : Forces 14 118 13 [1,4,11,0,9,10,3,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step113440 : Forces 14 118 13 [1,4,11,12,9,10,3,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step113441 : Forces 14 118 13 [1,4,11,0,9,10,3,12,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step113442 : Forces 14 118 13 [1,4,11,0,9,10,3,0,7,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step113443 : Forces 14 118 13 [1,4,11,0,9,10,3,0,7,0,12,6,2] [] Required := by
  refine priced 10007 [(455,p 0xd9aa495290712830941478e41872083902),(2727,p 0x2a529244841c2108)] ?_
  decide +kernel

theorem step66803 : Forces 14 118 12 [1,4,11,0,9,10,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step113439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113441⟩, True.intro⟩, step113442⟩, step113443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66804 : Forces 14 118 12 [1,4,0,11,9,10,3,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step66805 : Forces 14 118 12 [1,4,0,0,9,10,3,11,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step66806 : Forces 14 118 12 [1,4,0,0,9,10,3,0,7,11,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step66807 : Forces 14 118 12 [1,4,0,0,9,10,3,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step35073 : Forces 14 118 11 [1,4,0,0,9,10,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66803⟩, step66804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66805⟩, True.intro⟩, step66806⟩, step66807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35074 : Forces 14 118 11 [1,4,0,0,9,0,3,10,7,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6db354916a40a51c992628f2c518828c2),(277,p 0x6db2d4914a40a51c992628f2c518828c2),(834,p 0x6d529490e630b1c318818c2)] ?_
  decide +kernel

theorem step35075 : Forces 14 118 11 [1,4,0,0,9,0,3,0,7,10,0,6,2] [] Required := by
  refine priced 5001 [(484,p 0x6cd5a86ad254a41c990628f2c518828c2),(161,p 0x365ad44c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step66808 : Forces 14 118 12 [1,4,0,0,9,0,3,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66809 : Forces 14 118 12 [1,4,11,0,9,0,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step113444 : Forces 14 118 13 [1,4,0,11,9,0,3,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113445 : Forces 14 118 13 [1,4,12,11,9,0,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150608 : Forces 14 118 14 [1,4,0,11,9,12,3,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150609 : Forces 14 118 14 [1,4,13,11,9,12,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150610 : Forces 14 118 14 [1,4,0,11,9,12,3,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150611 : Forces 14 118 14 [1,4,0,11,9,12,3,0,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step113446 : Forces 14 118 13 [1,4,0,11,9,12,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150610⟩, True.intro⟩, step150611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150612 : Forces 14 118 14 [1,4,0,11,9,0,3,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150613 : Forces 14 118 14 [1,4,13,11,9,0,3,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150614 : Forces 14 118 14 [1,4,0,11,9,13,3,12,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150615 : Forces 14 118 14 [1,4,0,11,9,0,3,12,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step113447 : Forces 14 118 13 [1,4,0,11,9,0,3,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150613⟩, True.intro⟩, True.intro⟩, step150614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113448 : Forces 14 118 13 [1,4,0,11,9,0,3,0,7,12,10,6,2] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step66810 : Forces 14 118 12 [1,4,0,11,9,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step113444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113445⟩, True.intro⟩, True.intro⟩, step113446⟩, True.intro⟩, step113447⟩, True.intro⟩, step113448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113449 : Forces 14 118 13 [1,4,0,0,9,11,3,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113450 : Forces 14 118 13 [1,4,12,0,9,11,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150616 : Forces 14 118 14 [1,4,0,12,9,11,3,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150617 : Forces 14 118 14 [1,4,13,12,9,11,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150618 : Forces 14 118 14 [1,4,0,12,9,11,3,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150619 : Forces 14 118 14 [1,4,0,12,9,11,3,0,7,13,10,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step113451 : Forces 14 118 13 [1,4,0,12,9,11,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150618⟩, True.intro⟩, step150619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113452 : Forces 14 118 13 [1,4,0,0,9,11,3,12,7,0,10,6,2] [] Required := by
  refine priced 10004 [(250,p 0x366a922d4814a38f34518828c2),(313,p 0x366a922d4814a38f2c518828c2),(250,p 0x1b354914a40f2c518828c2),(187,p 0xd94a48b1c318818c2),(625,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step113453 : Forces 14 118 13 [1,4,0,0,9,11,3,0,7,12,10,6,2] [] Required := by
  refine priced 10001 [(714,p 0x2a520e250610828f2c518828c2),(357,p 0x13250710830b24418820c2),(358,p 0x13250710830b24318818c2)] ?_
  decide +kernel

theorem step66811 : Forces 14 118 12 [1,4,0,0,9,11,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step113449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113450⟩, step113451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113452⟩, True.intro⟩, step113453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66812 : Forces 14 118 12 [1,4,0,0,9,0,3,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step66813 : Forces 14 118 12 [1,4,0,0,9,0,3,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step35076 : Forces 14 118 11 [1,4,0,0,9,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step66808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66809⟩, step66810⟩, True.intro⟩, step66811⟩, True.intro⟩, step66812⟩, True.intro⟩, step66813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18617 : Forces 14 118 10 [1,4,0,0,9,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step35070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35071⟩, step35072⟩, True.intro⟩, step35073⟩, True.intro⟩, step35074⟩, True.intro⟩, step35075⟩, step35076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35077 : Forces 14 118 11 [1,4,0,0,0,9,3,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step66814 : Forces 14 118 12 [1,4,10,0,0,9,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step66815 : Forces 14 118 12 [1,4,10,11,0,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step150620 : Forces 14 118 14 [1,4,10,0,11,9,3,0,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step150621 : Forces 14 118 14 [1,4,10,13,11,9,3,0,7,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150622 : Forces 14 118 14 [1,4,10,0,11,9,3,13,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step150623 : Forces 14 118 14 [1,4,10,0,11,9,3,0,7,13,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step150624 : Forces 14 118 14 [1,4,10,0,11,9,3,0,7,0,13,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x5ca524992838841858841842082102),(2222,p 0x2a529244841c2108),(2223,p 0xa5282108)] ?_
  decide +kernel

theorem step113454 : Forces 14 118 13 [1,4,10,0,11,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step150620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150622⟩, True.intro⟩, step150623⟩, step150624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66816 : Forces 14 118 12 [1,4,10,0,11,9,3,0,7,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step113454
  decide +kernel

theorem step66817 : Forces 14 118 12 [1,4,10,0,0,9,3,11,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step66818 : Forces 14 118 12 [1,4,10,0,0,9,3,0,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step66819 : Forces 14 118 12 [1,4,10,0,0,9,3,0,7,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step35078 : Forces 14 118 11 [1,4,10,0,0,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66815⟩, step66816⟩, True.intro⟩, True.intro⟩, step66817⟩, True.intro⟩, step66818⟩, step66819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66820 : Forces 14 118 12 [1,4,0,10,0,9,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step66821 : Forces 14 118 12 [1,4,11,10,0,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step66822 : Forces 14 118 12 [1,4,0,10,11,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step66823 : Forces 14 118 12 [1,4,0,10,0,9,3,11,7,0,0,6,2] [] Required := by
  refine priced 9998 [(217,p 0x1b6cb524529029472239482c418820c2),(544,p 0x1b6cb5245290294722394824418820c2),(217,p 0xdb65292294822394824418820c2),(326,p 0xdb6529229481e314824418820c2),(326,p 0x1b2d4a1e294824418820c2)] ?_
  decide +kernel

theorem step66824 : Forces 14 118 12 [1,4,0,10,0,9,3,0,7,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step150625 : Forces 14 118 14 [1,4,0,10,0,9,3,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150626 : Forces 14 118 14 [1,4,13,10,0,9,3,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168303 : Forces 14 118 15 [1,4,0,10,13,9,3,0,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168304 : Forces 14 118 15 [1,4,14,10,13,9,3,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168305 : Forces 14 118 15 [1,4,0,10,13,9,3,14,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step168306 : Forces 14 118 15 [1,4,0,10,13,9,3,0,7,14,11,6,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step150627 : Forces 14 118 14 [1,4,0,10,13,9,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step168303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168305⟩, True.intro⟩, step168306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150628 : Forces 14 118 14 [1,4,0,10,0,9,3,13,7,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x365a9229481e394824418820c2),(1,p 0x1729491e294824318818c2)] ?_
  decide +kernel

theorem step150629 : Forces 14 118 14 [1,4,0,10,0,9,3,0,7,13,11,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step113455 : Forces 14 118 13 [1,4,0,10,0,9,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step150625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150626⟩, True.intro⟩, step150627⟩, True.intro⟩, True.intro⟩, step150628⟩, True.intro⟩, step150629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66825 : Forces 14 118 12 [1,4,0,10,0,9,3,0,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step113455
  decide +kernel

theorem step35079 : Forces 14 118 11 [1,4,0,10,0,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66821⟩, True.intro⟩, step66822⟩, True.intro⟩, True.intro⟩, step66823⟩, True.intro⟩, step66824⟩, step66825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66826 : Forces 14 118 12 [1,4,0,0,10,9,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step150630 : Forces 14 118 14 [1,4,11,0,10,9,3,0,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step150631 : Forces 14 118 14 [1,4,11,13,10,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step150632 : Forces 14 118 14 [1,4,11,0,10,9,3,13,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step168307 : Forces 14 118 15 [1,4,11,0,10,9,3,0,7,13,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168308 : Forces 14 118 15 [1,4,11,14,10,9,3,0,7,13,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab49729071483094144208)] ?_
  decide +kernel

theorem step168309 : Forces 14 118 15 [1,4,11,0,10,9,3,14,7,13,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step168310 : Forces 14 118 15 [1,4,11,0,10,9,3,0,7,13,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step150633 : Forces 14 118 14 [1,4,11,0,10,9,3,0,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step168307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168309⟩, True.intro⟩, True.intro⟩, step168310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150634 : Forces 14 118 14 [1,4,11,0,10,9,3,0,7,0,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step113456 : Forces 14 118 13 [1,4,11,0,10,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step150630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150632⟩, True.intro⟩, step150633⟩, step150634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66827 : Forces 14 118 12 [1,4,11,0,10,9,3,0,7,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step113456
  decide +kernel

theorem step66828 : Forces 14 118 12 [1,4,0,11,10,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step66829 : Forces 14 118 12 [1,4,0,0,10,9,3,11,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step66830 : Forces 14 118 12 [1,4,0,0,10,9,3,0,7,11,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step66831 : Forces 14 118 12 [1,4,0,0,10,9,3,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step35080 : Forces 14 118 11 [1,4,0,0,10,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66827⟩, step66828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66829⟩, True.intro⟩, step66830⟩, step66831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35081 : Forces 14 118 11 [1,4,0,0,0,9,3,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step66832 : Forces 14 118 12 [1,4,0,0,0,9,3,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150635 : Forces 14 118 14 [1,4,11,0,0,9,3,0,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step150636 : Forces 14 118 14 [1,4,11,13,0,9,3,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step168311 : Forces 14 118 15 [1,4,11,0,13,9,3,0,7,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168312 : Forces 14 118 15 [1,4,11,14,13,9,3,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step168313 : Forces 14 118 15 [1,4,11,0,13,9,3,14,7,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step168314 : Forces 14 118 15 [1,4,11,0,13,9,3,0,7,10,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step150637 : Forces 14 118 14 [1,4,11,0,13,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step168311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168313⟩, True.intro⟩, True.intro⟩, step168314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150638 : Forces 14 118 14 [1,4,11,0,0,9,3,13,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150639 : Forces 14 118 14 [1,4,11,0,0,9,3,0,7,10,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step113457 : Forces 14 118 13 [1,4,11,0,0,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step150635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150636⟩, step150637⟩, True.intro⟩, True.intro⟩, step150638⟩, True.intro⟩, True.intro⟩, step150639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66833 : Forces 14 118 12 [1,4,11,0,0,9,3,0,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step113457
  decide +kernel

theorem step66834 : Forces 14 118 12 [1,4,0,11,0,9,3,0,7,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step66835 : Forces 14 118 12 [1,4,0,0,11,9,3,0,7,10,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e290612828f2c518828c2),(278,p 0x366ad435692a520e250610828f2c518828c2),(555,p 0x1b356a1ab495290712830f2c418820c2),(1111,p 0x18c6)] ?_
  decide +kernel

theorem step66836 : Forces 14 118 12 [1,4,0,0,0,9,3,11,7,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step66837 : Forces 14 118 12 [1,4,0,0,0,9,3,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step35082 : Forces 14 118 11 [1,4,0,0,0,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step66832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66833⟩, step66834⟩, step66835⟩, True.intro⟩, True.intro⟩, step66836⟩, True.intro⟩, True.intro⟩, step66837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66838 : Forces 14 118 12 [1,4,0,0,0,9,3,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step66839 : Forces 14 118 12 [1,4,11,0,0,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step150640 : Forces 14 118 14 [1,4,0,11,0,9,3,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150641 : Forces 14 118 14 [1,4,13,11,0,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168315 : Forces 14 118 15 [1,4,0,11,13,9,3,0,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168316 : Forces 14 118 15 [1,4,14,11,13,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168317 : Forces 14 118 15 [1,4,0,11,13,9,3,14,7,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step168318 : Forces 14 118 15 [1,4,0,11,13,9,3,0,7,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step150642 : Forces 14 118 14 [1,4,0,11,13,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step168315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168317⟩, True.intro⟩, step168318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150643 : Forces 14 118 14 [1,4,0,11,0,9,3,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150644 : Forces 14 118 14 [1,4,0,11,0,9,3,0,7,13,10,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step113458 : Forces 14 118 13 [1,4,0,11,0,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150641⟩, True.intro⟩, step150642⟩, True.intro⟩, True.intro⟩, step150643⟩, True.intro⟩, step150644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66840 : Forces 14 118 12 [1,4,0,11,0,9,3,0,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step113458
  decide +kernel

theorem step150645 : Forces 14 118 14 [1,4,0,0,11,9,3,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150646 : Forces 14 118 14 [1,4,13,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168319 : Forces 14 118 15 [1,4,0,13,11,9,3,0,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168320 : Forces 14 118 15 [1,4,14,13,11,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168321 : Forces 14 118 15 [1,4,0,13,11,9,3,14,7,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step168322 : Forces 14 118 15 [1,4,0,13,11,9,3,0,7,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step150647 : Forces 14 118 14 [1,4,0,13,11,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step168319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168321⟩, True.intro⟩, step168322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150648 : Forces 14 118 14 [1,4,0,0,11,9,3,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150649 : Forces 14 118 14 [1,4,0,0,11,9,3,0,7,13,10,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step113459 : Forces 14 118 13 [1,4,0,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150646⟩, step150647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150648⟩, True.intro⟩, step150649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66841 : Forces 14 118 12 [1,4,0,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step113459
  decide +kernel

theorem step66842 : Forces 14 118 12 [1,4,0,0,0,9,3,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step66843 : Forces 14 118 12 [1,4,0,0,0,9,3,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step35083 : Forces 14 118 11 [1,4,0,0,0,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step66838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66839⟩, step66840⟩, step66841⟩, True.intro⟩, True.intro⟩, step66842⟩, True.intro⟩, step66843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18618 : Forces 14 118 10 [1,4,0,0,0,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step35077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35078⟩, step35079⟩, step35080⟩, True.intro⟩, True.intro⟩, step35081⟩, True.intro⟩, step35082⟩, step35083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18619 : Forces 14 118 10 [1,4,0,0,0,0,3,9,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step18620 : Forces 14 118 10 [1,4,0,0,0,0,3,0,7,9,0,6,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

end Pure14L118
