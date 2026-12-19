import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32518 : Forces 13 101 9 [1,3,0,6,0,0,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step32519 : Forces 13 101 9 [1,3,8,6,0,0,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step69490 : Forces 13 101 10 [1,3,0,6,8,0,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69491 : Forces 13 101 10 [1,3,9,6,8,0,5,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step69492 : Forces 13 101 10 [1,3,0,6,8,9,5,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step69493 : Forces 13 101 10 [1,3,0,6,8,0,5,9,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step126620 : Forces 13 101 11 [1,3,0,6,8,0,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126621 : Forces 13 101 11 [1,3,10,6,8,0,5,0,7,9,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step126622 : Forces 13 101 11 [1,3,0,6,8,10,5,0,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step126623 : Forces 13 101 11 [1,3,0,6,8,0,5,10,7,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step200865 : Forces 13 101 12 [1,3,0,6,8,0,5,0,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200866 : Forces 13 101 12 [1,3,11,6,8,0,5,0,7,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step200867 : Forces 13 101 12 [1,3,0,6,8,11,5,0,7,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step200868 : Forces 13 101 12 [1,3,0,6,8,0,5,11,7,9,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126624 : Forces 13 101 11 [1,3,0,6,8,0,5,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step200865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200866⟩, True.intro⟩, True.intro⟩, step200867⟩, True.intro⟩, step200868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69494 : Forces 13 101 10 [1,3,0,6,8,0,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step126620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126621⟩, True.intro⟩, True.intro⟩, step126622⟩, True.intro⟩, step126623⟩, True.intro⟩, True.intro⟩, step126624⟩, True.intro⟩
  decide +kernel

theorem step126625 : Forces 13 101 11 [1,3,0,6,8,0,5,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126626 : Forces 13 101 11 [1,3,10,6,8,0,5,0,7,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step291066 : Forces 13 101 13 [1,3,0,6,8,10,5,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291067 : Forces 13 101 13 [1,3,12,6,8,10,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291068 : Forces 13 101 13 [1,3,0,6,8,10,5,12,7,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step291069 : Forces 13 101 13 [1,3,0,6,8,10,5,0,7,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step200869 : Forces 13 101 12 [1,3,0,6,8,10,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step291066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291068⟩, True.intro⟩, step291069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126627 : Forces 13 101 11 [1,3,0,6,8,10,5,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200869
  decide +kernel

theorem step126628 : Forces 13 101 11 [1,3,0,6,8,0,5,10,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step291070 : Forces 13 101 13 [1,3,0,6,8,0,5,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291071 : Forces 13 101 13 [1,3,12,6,8,0,5,0,7,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step291072 : Forces 13 101 13 [1,3,0,6,8,12,5,0,7,10,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step291073 : Forces 13 101 13 [1,3,0,6,8,0,5,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step200870 : Forces 13 101 12 [1,3,0,6,8,0,5,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step291070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291071⟩, True.intro⟩, True.intro⟩, step291072⟩, True.intro⟩, step291073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126629 : Forces 13 101 11 [1,3,0,6,8,0,5,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200870
  decide +kernel

theorem step69495 : Forces 13 101 10 [1,3,0,6,8,0,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step126625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126626⟩, True.intro⟩, True.intro⟩, step126627⟩, True.intro⟩, step126628⟩, True.intro⟩, step126629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32520 : Forces 13 101 9 [1,3,0,6,8,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69491⟩, True.intro⟩, True.intro⟩, step69492⟩, True.intro⟩, step69493⟩, True.intro⟩, step69494⟩, step69495⟩, True.intro⟩
  decide +kernel

theorem step69496 : Forces 13 101 10 [1,3,0,6,0,8,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69497 : Forces 13 101 10 [1,3,9,6,0,8,5,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126630 : Forces 13 101 11 [1,3,0,6,9,8,5,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step126631 : Forces 13 101 11 [1,3,10,6,9,8,5,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126632 : Forces 13 101 11 [1,3,0,6,9,8,5,10,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step126633 : Forces 13 101 11 [1,3,0,6,9,8,5,0,7,10,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step200871 : Forces 13 101 12 [1,3,0,6,9,8,5,0,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step200872 : Forces 13 101 12 [1,3,11,6,9,8,5,0,7,0,10,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step200873 : Forces 13 101 12 [1,3,0,6,9,8,5,11,7,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step200874 : Forces 13 101 12 [1,3,0,6,9,8,5,0,7,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step126634 : Forces 13 101 11 [1,3,0,6,9,8,5,0,7,0,10,2] [] Required := by
  refine splitGap ?_ step200871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200873⟩, True.intro⟩, step200874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69498 : Forces 13 101 10 [1,3,0,6,9,8,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step126630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126632⟩, True.intro⟩, step126633⟩, step126634⟩, True.intro⟩
  decide +kernel

theorem step126635 : Forces 13 101 11 [1,3,0,6,0,8,5,9,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step126636 : Forces 13 101 11 [1,3,10,6,0,8,5,9,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step126637 : Forces 13 101 11 [1,3,0,6,10,8,5,9,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step126638 : Forces 13 101 11 [1,3,0,6,0,8,5,9,7,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200875 : Forces 13 101 12 [1,3,0,6,0,8,5,9,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step200876 : Forces 13 101 12 [1,3,11,6,0,8,5,9,7,0,10,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step200877 : Forces 13 101 12 [1,3,0,6,11,8,5,9,7,0,10,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520528e34618830c2),(294,p 0xc98a48c520528e34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step200878 : Forces 13 101 12 [1,3,0,6,0,8,5,9,7,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step126639 : Forces 13 101 11 [1,3,0,6,0,8,5,9,7,0,10,2] [] Required := by
  refine splitGap ?_ step200875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200876⟩, True.intro⟩, step200877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69499 : Forces 13 101 10 [1,3,0,6,0,8,5,9,7,0,0,2] [] Required := by
  refine splitGap ?_ step126635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126636⟩, True.intro⟩, step126637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126638⟩, step126639⟩, True.intro⟩
  decide +kernel

theorem step69500 : Forces 13 101 10 [1,3,0,6,0,8,5,0,7,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126640 : Forces 13 101 11 [1,3,0,6,0,8,5,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step126641 : Forces 13 101 11 [1,3,10,6,0,8,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step291074 : Forces 13 101 13 [1,3,0,6,10,8,5,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291075 : Forces 13 101 13 [1,3,12,6,10,8,5,0,7,0,9,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step291076 : Forces 13 101 13 [1,3,0,6,10,8,5,12,7,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step291077 : Forces 13 101 13 [1,3,0,6,10,8,5,0,7,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step200879 : Forces 13 101 12 [1,3,0,6,10,8,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step291074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291076⟩, True.intro⟩, step291077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126642 : Forces 13 101 11 [1,3,0,6,10,8,5,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200879
  decide +kernel

theorem step291078 : Forces 13 101 13 [1,3,0,6,0,8,5,10,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291079 : Forces 13 101 13 [1,3,12,6,0,8,5,10,7,0,9,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step291080 : Forces 13 101 13 [1,3,0,6,12,8,5,10,7,0,9,2] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step291081 : Forces 13 101 13 [1,3,0,6,0,8,5,10,7,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step200880 : Forces 13 101 12 [1,3,0,6,0,8,5,10,7,0,9,2] [] Required := by
  refine splitGap ?_ step291078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291079⟩, True.intro⟩, step291080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126643 : Forces 13 101 11 [1,3,0,6,0,8,5,10,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200880
  decide +kernel

theorem step291082 : Forces 13 101 13 [1,3,0,6,0,8,5,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291083 : Forces 13 101 13 [1,3,12,6,0,8,5,0,7,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step291084 : Forces 13 101 13 [1,3,0,6,12,8,5,0,7,10,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step291085 : Forces 13 101 13 [1,3,0,6,0,8,5,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step200881 : Forces 13 101 12 [1,3,0,6,0,8,5,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step291082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291083⟩, True.intro⟩, step291084⟩, True.intro⟩, True.intro⟩, step291085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126644 : Forces 13 101 11 [1,3,0,6,0,8,5,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200881
  decide +kernel

theorem step69501 : Forces 13 101 10 [1,3,0,6,0,8,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step126640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126641⟩, True.intro⟩, step126642⟩, True.intro⟩, True.intro⟩, step126643⟩, True.intro⟩, step126644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32521 : Forces 13 101 9 [1,3,0,6,0,8,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69497⟩, True.intro⟩, step69498⟩, True.intro⟩, True.intro⟩, step69499⟩, True.intro⟩, step69500⟩, step69501⟩, True.intro⟩
  decide +kernel

theorem step69502 : Forces 13 101 10 [1,3,0,6,0,0,5,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step69503 : Forces 13 101 10 [1,3,9,6,0,0,5,8,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step69504 : Forces 13 101 10 [1,3,0,6,9,0,5,8,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step126645 : Forces 13 101 11 [1,3,0,6,0,9,5,8,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step126646 : Forces 13 101 11 [1,3,10,6,0,9,5,8,7,0,0,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step126647 : Forces 13 101 11 [1,3,0,6,10,9,5,8,7,0,0,2] [] Required := by
  refine priced 40 [(1,p 0x32c98a48c520628e2c518828c2),(2,p 0x1964c52452902c518828c2),(1,p 0xcb262922c518818c2),(2,p 0xcb252921c318818c2),(1,p 0x62d6),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step126648 : Forces 13 101 11 [1,3,0,6,0,9,5,8,7,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200882 : Forces 13 101 12 [1,3,0,6,0,9,5,8,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step200883 : Forces 13 101 12 [1,3,11,6,0,9,5,8,7,0,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step200884 : Forces 13 101 12 [1,3,0,6,11,9,5,8,7,0,10,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step200885 : Forces 13 101 12 [1,3,0,6,0,9,5,8,7,11,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step126649 : Forces 13 101 11 [1,3,0,6,0,9,5,8,7,0,10,2] [] Required := by
  refine splitGap ?_ step200882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200883⟩, True.intro⟩, step200884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69505 : Forces 13 101 10 [1,3,0,6,0,9,5,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step126645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126646⟩, True.intro⟩, step126647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126648⟩, step126649⟩, True.intro⟩
  decide +kernel

theorem step69506 : Forces 13 101 10 [1,3,0,6,0,0,5,8,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step126650 : Forces 13 101 11 [1,3,0,6,0,0,5,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step126651 : Forces 13 101 11 [1,3,10,6,0,0,5,8,7,0,9,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step126652 : Forces 13 101 11 [1,3,0,6,10,0,5,8,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step126653 : Forces 13 101 11 [1,3,0,6,0,10,5,8,7,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step126654 : Forces 13 101 11 [1,3,0,6,0,0,5,8,7,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step69507 : Forces 13 101 10 [1,3,0,6,0,0,5,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step126650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126651⟩, True.intro⟩, step126652⟩, step126653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32522 : Forces 13 101 9 [1,3,0,6,0,0,5,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step69502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69503⟩, True.intro⟩, step69504⟩, step69505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69506⟩, step69507⟩, True.intro⟩
  decide +kernel

theorem step69508 : Forces 13 101 10 [1,3,0,6,0,0,5,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step69509 : Forces 13 101 10 [1,3,9,6,0,0,5,0,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step69510 : Forces 13 101 10 [1,3,0,6,9,0,5,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step69511 : Forces 13 101 10 [1,3,0,6,0,9,5,0,7,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69512 : Forces 13 101 10 [1,3,0,6,0,0,5,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step126655 : Forces 13 101 11 [1,3,0,6,0,0,5,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step126656 : Forces 13 101 11 [1,3,10,6,0,0,5,0,7,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step291086 : Forces 13 101 13 [1,3,0,6,10,0,5,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291087 : Forces 13 101 13 [1,3,12,6,10,0,5,0,7,8,9,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step291088 : Forces 13 101 13 [1,3,0,6,10,12,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291089 : Forces 13 101 13 [1,3,0,6,10,0,5,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step200886 : Forces 13 101 12 [1,3,0,6,10,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step291086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291087⟩, True.intro⟩, True.intro⟩, step291088⟩, True.intro⟩, step291089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126657 : Forces 13 101 11 [1,3,0,6,10,0,5,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200886
  decide +kernel

theorem step126658 : Forces 13 101 11 [1,3,0,6,0,10,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126659 : Forces 13 101 11 [1,3,0,6,0,0,5,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step69513 : Forces 13 101 10 [1,3,0,6,0,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step126655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126656⟩, True.intro⟩, step126657⟩, step126658⟩, True.intro⟩, step126659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32523 : Forces 13 101 9 [1,3,0,6,0,0,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step69508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69509⟩, True.intro⟩, step69510⟩, step69511⟩, True.intro⟩, step69512⟩, True.intro⟩, True.intro⟩, step69513⟩, True.intro⟩
  decide +kernel

theorem step69514 : Forces 13 101 10 [1,3,0,6,0,0,5,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step69515 : Forces 13 101 10 [1,3,9,6,0,0,5,0,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step200887 : Forces 13 101 12 [1,3,0,6,9,0,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200888 : Forces 13 101 12 [1,3,11,6,9,0,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step291090 : Forces 13 101 13 [1,3,0,6,9,11,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291091 : Forces 13 101 13 [1,3,12,6,9,11,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step370212 : Forces 13 101 14 [1,3,0,6,9,11,5,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370213 : Forces 13 101 14 [1,3,13,6,9,11,5,12,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step370214 : Forces 13 101 14 [1,3,0,6,9,11,5,12,7,13,8,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step291092 : Forces 13 101 13 [1,3,0,6,9,11,5,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step370212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291093 : Forces 13 101 13 [1,3,0,6,9,11,5,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step200889 : Forces 13 101 12 [1,3,0,6,9,11,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step291090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291092⟩, True.intro⟩, step291093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291094 : Forces 13 101 13 [1,3,0,6,9,0,5,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291095 : Forces 13 101 13 [1,3,12,6,9,0,5,11,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step370215 : Forces 13 101 14 [1,3,0,6,9,12,5,11,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370216 : Forces 13 101 14 [1,3,13,6,9,12,5,11,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step370217 : Forces 13 101 14 [1,3,0,6,9,12,5,11,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291096 : Forces 13 101 13 [1,3,0,6,9,12,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step370215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291097 : Forces 13 101 13 [1,3,0,6,9,0,5,11,7,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step200890 : Forces 13 101 12 [1,3,0,6,9,0,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step291094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291095⟩, True.intro⟩, True.intro⟩, step291096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291098 : Forces 13 101 13 [1,3,0,6,9,0,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291099 : Forces 13 101 13 [1,3,12,6,9,0,5,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step291100 : Forces 13 101 13 [1,3,0,6,9,12,5,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step291101 : Forces 13 101 13 [1,3,0,6,9,0,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step200891 : Forces 13 101 12 [1,3,0,6,9,0,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step291098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291099⟩, True.intro⟩, True.intro⟩, step291100⟩, True.intro⟩, step291101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126660 : Forces 13 101 11 [1,3,0,6,9,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step200887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200888⟩, True.intro⟩, True.intro⟩, step200889⟩, True.intro⟩, step200890⟩, True.intro⟩, step200891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69516 : Forces 13 101 10 [1,3,0,6,9,0,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126660
  decide +kernel

theorem step200892 : Forces 13 101 12 [1,3,0,6,0,9,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200893 : Forces 13 101 12 [1,3,11,6,0,9,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step291102 : Forces 13 101 13 [1,3,0,6,11,9,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291103 : Forces 13 101 13 [1,3,12,6,11,9,5,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step291104 : Forces 13 101 13 [1,3,0,6,11,9,5,12,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step291105 : Forces 13 101 13 [1,3,0,6,11,9,5,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step200894 : Forces 13 101 12 [1,3,0,6,11,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step291102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291104⟩, True.intro⟩, step291105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291106 : Forces 13 101 13 [1,3,0,6,0,9,5,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291107 : Forces 13 101 13 [1,3,12,6,0,9,5,11,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step291108 : Forces 13 101 13 [1,3,0,6,12,9,5,11,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291109 : Forces 13 101 13 [1,3,0,6,0,9,5,11,7,12,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step200895 : Forces 13 101 12 [1,3,0,6,0,9,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step291106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291107⟩, True.intro⟩, step291108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291110 : Forces 13 101 13 [1,3,0,6,0,9,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291111 : Forces 13 101 13 [1,3,12,6,0,9,5,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step291112 : Forces 13 101 13 [1,3,0,6,12,9,5,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step291113 : Forces 13 101 13 [1,3,0,6,0,9,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step200896 : Forces 13 101 12 [1,3,0,6,0,9,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step291110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291111⟩, True.intro⟩, step291112⟩, True.intro⟩, True.intro⟩, step291113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126661 : Forces 13 101 11 [1,3,0,6,0,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step200892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200893⟩, True.intro⟩, step200894⟩, True.intro⟩, True.intro⟩, step200895⟩, True.intro⟩, step200896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69517 : Forces 13 101 10 [1,3,0,6,0,9,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126661
  decide +kernel

theorem step200897 : Forces 13 101 12 [1,3,0,6,0,0,5,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step200898 : Forces 13 101 12 [1,3,11,6,0,0,5,9,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step291114 : Forces 13 101 13 [1,3,0,6,11,0,5,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291115 : Forces 13 101 13 [1,3,12,6,11,0,5,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step291116 : Forces 13 101 13 [1,3,0,6,11,12,5,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step291117 : Forces 13 101 13 [1,3,0,6,11,0,5,9,7,12,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step200899 : Forces 13 101 12 [1,3,0,6,11,0,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step291114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291115⟩, True.intro⟩, True.intro⟩, step291116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200900 : Forces 13 101 12 [1,3,0,6,0,11,5,9,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step200901 : Forces 13 101 12 [1,3,0,6,0,0,5,9,7,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step126662 : Forces 13 101 11 [1,3,0,6,0,0,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step200897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200898⟩, True.intro⟩, step200899⟩, step200900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69518 : Forces 13 101 10 [1,3,0,6,0,0,5,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126662
  decide +kernel

theorem step200902 : Forces 13 101 12 [1,3,0,6,0,0,5,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step200903 : Forces 13 101 12 [1,3,11,6,0,0,5,0,7,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200904 : Forces 13 101 12 [1,3,0,6,11,0,5,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step200905 : Forces 13 101 12 [1,3,0,6,0,11,5,0,7,9,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step200906 : Forces 13 101 12 [1,3,0,6,0,0,5,11,7,9,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126663 : Forces 13 101 11 [1,3,0,6,0,0,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step200902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200903⟩, True.intro⟩, step200904⟩, step200905⟩, True.intro⟩, step200906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69519 : Forces 13 101 10 [1,3,0,6,0,0,5,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126663
  decide +kernel

theorem step32524 : Forces 13 101 9 [1,3,0,6,0,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step69514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69515⟩, True.intro⟩, step69516⟩, step69517⟩, True.intro⟩, step69518⟩, True.intro⟩, step69519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14520 : Forces 13 101 8 [1,3,0,6,0,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32519⟩, True.intro⟩, step32520⟩, step32521⟩, True.intro⟩, step32522⟩, True.intro⟩, step32523⟩, step32524⟩, True.intro⟩
  decide +kernel

end Pure13L101
