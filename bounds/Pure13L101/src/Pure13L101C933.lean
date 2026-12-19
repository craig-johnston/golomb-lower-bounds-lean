import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33090 : Forces 13 101 9 [1,3,0,6,0,7,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step33091 : Forces 13 101 9 [1,3,8,6,0,7,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step71002 : Forces 13 101 10 [1,3,0,6,8,7,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step71003 : Forces 13 101 10 [1,3,9,6,8,7,0,0,5,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step128972 : Forces 13 101 11 [1,3,0,6,8,7,9,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step128973 : Forces 13 101 11 [1,3,10,6,8,7,9,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step128974 : Forces 13 101 11 [1,3,0,6,8,7,9,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128975 : Forces 13 101 11 [1,3,0,6,8,7,9,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step203661 : Forces 13 101 12 [1,3,0,6,8,7,9,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203662 : Forces 13 101 12 [1,3,11,6,8,7,9,0,5,0,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step203663 : Forces 13 101 12 [1,3,0,6,8,7,9,11,5,0,10,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203664 : Forces 13 101 12 [1,3,0,6,8,7,9,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step128976 : Forces 13 101 11 [1,3,0,6,8,7,9,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203663⟩, True.intro⟩, step203664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71004 : Forces 13 101 10 [1,3,0,6,8,7,9,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step128972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128974⟩, True.intro⟩, step128975⟩, step128976⟩, True.intro⟩
  decide +kernel

theorem step71005 : Forces 13 101 10 [1,3,0,6,8,7,0,9,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step71006 : Forces 13 101 10 [1,3,0,6,8,7,0,0,5,9,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step128977 : Forces 13 101 11 [1,3,0,6,8,7,0,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step128978 : Forces 13 101 11 [1,3,10,6,8,7,0,0,5,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step294396 : Forces 13 101 13 [1,3,0,6,8,7,10,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294397 : Forces 13 101 13 [1,3,12,6,8,7,10,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step294398 : Forces 13 101 13 [1,3,0,6,8,7,10,12,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294399 : Forces 13 101 13 [1,3,0,6,8,7,10,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step203665 : Forces 13 101 12 [1,3,0,6,8,7,10,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294398⟩, True.intro⟩, step294399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128979 : Forces 13 101 11 [1,3,0,6,8,7,10,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203665
  decide +kernel

theorem step128980 : Forces 13 101 11 [1,3,0,6,8,7,0,10,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128981 : Forces 13 101 11 [1,3,0,6,8,7,0,0,5,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step71007 : Forces 13 101 10 [1,3,0,6,8,7,0,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step128977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128979⟩, step128980⟩, True.intro⟩, step128981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33092 : Forces 13 101 9 [1,3,0,6,8,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71004⟩, step71005⟩, True.intro⟩, step71006⟩, step71007⟩, True.intro⟩
  decide +kernel

theorem step71008 : Forces 13 101 10 [1,3,0,6,0,7,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step71009 : Forces 13 101 10 [1,3,9,6,0,7,8,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step71010 : Forces 13 101 10 [1,3,0,6,9,7,8,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step128982 : Forces 13 101 11 [1,3,0,6,0,7,8,9,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step128983 : Forces 13 101 11 [1,3,10,6,0,7,8,9,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step128984 : Forces 13 101 11 [1,3,0,6,10,7,8,9,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step128985 : Forces 13 101 11 [1,3,0,6,0,7,8,9,5,10,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step203666 : Forces 13 101 12 [1,3,0,6,0,7,8,9,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step203667 : Forces 13 101 12 [1,3,11,6,0,7,8,9,5,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step203668 : Forces 13 101 12 [1,3,0,6,11,7,8,9,5,0,10,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step203669 : Forces 13 101 12 [1,3,0,6,0,7,8,9,5,11,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step128986 : Forces 13 101 11 [1,3,0,6,0,7,8,9,5,0,10,2] [] Required := by
  refine splitGap ?_ step203666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203667⟩, True.intro⟩, step203668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71011 : Forces 13 101 10 [1,3,0,6,0,7,8,9,5,0,0,2] [] Required := by
  refine splitGap ?_ step128982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128983⟩, True.intro⟩, step128984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128985⟩, step128986⟩, True.intro⟩
  decide +kernel

theorem step71012 : Forces 13 101 10 [1,3,0,6,0,7,8,0,5,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step128987 : Forces 13 101 11 [1,3,0,6,0,7,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step128988 : Forces 13 101 11 [1,3,10,6,0,7,8,0,5,0,9,2] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step294400 : Forces 13 101 13 [1,3,0,6,10,7,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294401 : Forces 13 101 13 [1,3,12,6,10,7,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step294402 : Forces 13 101 13 [1,3,0,6,10,7,8,12,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294403 : Forces 13 101 13 [1,3,0,6,10,7,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step203670 : Forces 13 101 12 [1,3,0,6,10,7,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294402⟩, True.intro⟩, step294403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128989 : Forces 13 101 11 [1,3,0,6,10,7,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203670
  decide +kernel

theorem step128990 : Forces 13 101 11 [1,3,0,6,0,7,8,10,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step128991 : Forces 13 101 11 [1,3,0,6,0,7,8,0,5,10,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step71013 : Forces 13 101 10 [1,3,0,6,0,7,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step128987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128988⟩, True.intro⟩, step128989⟩, True.intro⟩, True.intro⟩, step128990⟩, True.intro⟩, step128991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33093 : Forces 13 101 9 [1,3,0,6,0,7,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71009⟩, True.intro⟩, step71010⟩, True.intro⟩, True.intro⟩, step71011⟩, True.intro⟩, step71012⟩, step71013⟩, True.intro⟩
  decide +kernel

theorem step71014 : Forces 13 101 10 [1,3,0,6,0,7,0,8,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71015 : Forces 13 101 10 [1,3,9,6,0,7,0,8,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step71016 : Forces 13 101 10 [1,3,0,6,9,7,0,8,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step128992 : Forces 13 101 11 [1,3,0,6,0,7,9,8,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step128993 : Forces 13 101 11 [1,3,10,6,0,7,9,8,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step128994 : Forces 13 101 11 [1,3,0,6,10,7,9,8,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step128995 : Forces 13 101 11 [1,3,0,6,0,7,9,8,5,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step203671 : Forces 13 101 12 [1,3,0,6,0,7,9,8,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step203672 : Forces 13 101 12 [1,3,11,6,0,7,9,8,5,0,10,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step203673 : Forces 13 101 12 [1,3,0,6,11,7,9,8,5,0,10,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step203674 : Forces 13 101 12 [1,3,0,6,0,7,9,8,5,11,10,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step128996 : Forces 13 101 11 [1,3,0,6,0,7,9,8,5,0,10,2] [] Required := by
  refine splitGap ?_ step203671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203672⟩, True.intro⟩, step203673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71017 : Forces 13 101 10 [1,3,0,6,0,7,9,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step128992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128993⟩, True.intro⟩, step128994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128995⟩, step128996⟩, True.intro⟩
  decide +kernel

theorem step71018 : Forces 13 101 10 [1,3,0,6,0,7,0,8,5,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step128997 : Forces 13 101 11 [1,3,0,6,0,7,0,8,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128998 : Forces 13 101 11 [1,3,10,6,0,7,0,8,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step294404 : Forces 13 101 13 [1,3,0,6,10,7,0,8,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294405 : Forces 13 101 13 [1,3,12,6,10,7,0,8,5,0,9,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step294406 : Forces 13 101 13 [1,3,0,6,10,7,12,8,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294407 : Forces 13 101 13 [1,3,0,6,10,7,0,8,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step203675 : Forces 13 101 12 [1,3,0,6,10,7,0,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step294404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294406⟩, True.intro⟩, True.intro⟩, step294407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128999 : Forces 13 101 11 [1,3,0,6,10,7,0,8,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203675
  decide +kernel

theorem step294408 : Forces 13 101 13 [1,3,0,6,0,7,10,8,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294409 : Forces 13 101 13 [1,3,12,6,0,7,10,8,5,0,9,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step294410 : Forces 13 101 13 [1,3,0,6,12,7,10,8,5,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step294411 : Forces 13 101 13 [1,3,0,6,0,7,10,8,5,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step203676 : Forces 13 101 12 [1,3,0,6,0,7,10,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step294408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294409⟩, True.intro⟩, step294410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129000 : Forces 13 101 11 [1,3,0,6,0,7,10,8,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203676
  decide +kernel

theorem step129001 : Forces 13 101 11 [1,3,0,6,0,7,0,8,5,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step71019 : Forces 13 101 10 [1,3,0,6,0,7,0,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step128997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128998⟩, True.intro⟩, step128999⟩, True.intro⟩, step129000⟩, True.intro⟩, True.intro⟩, step129001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33094 : Forces 13 101 9 [1,3,0,6,0,7,0,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step71014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71015⟩, True.intro⟩, step71016⟩, True.intro⟩, step71017⟩, True.intro⟩, True.intro⟩, step71018⟩, step71019⟩, True.intro⟩
  decide +kernel

theorem step71020 : Forces 13 101 10 [1,3,0,6,0,7,0,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71021 : Forces 13 101 10 [1,3,9,6,0,7,0,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step129002 : Forces 13 101 11 [1,3,0,6,9,7,0,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129003 : Forces 13 101 11 [1,3,10,6,9,7,0,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step203677 : Forces 13 101 12 [1,3,0,6,9,7,10,0,5,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203678 : Forces 13 101 12 [1,3,11,6,9,7,10,0,5,8,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step203679 : Forces 13 101 12 [1,3,0,6,9,7,10,11,5,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203680 : Forces 13 101 12 [1,3,0,6,9,7,10,0,5,8,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step129004 : Forces 13 101 11 [1,3,0,6,9,7,10,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step203677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203679⟩, True.intro⟩, True.intro⟩, step203680⟩, True.intro⟩
  decide +kernel

theorem step129005 : Forces 13 101 11 [1,3,0,6,9,7,0,10,5,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step203681 : Forces 13 101 12 [1,3,0,6,9,7,0,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step203682 : Forces 13 101 12 [1,3,11,6,9,7,0,0,5,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step203683 : Forces 13 101 12 [1,3,0,6,9,7,11,0,5,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step203684 : Forces 13 101 12 [1,3,0,6,9,7,0,11,5,8,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step129006 : Forces 13 101 11 [1,3,0,6,9,7,0,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step203681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203683⟩, step203684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71022 : Forces 13 101 10 [1,3,0,6,9,7,0,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129004⟩, step129005⟩, True.intro⟩, True.intro⟩, step129006⟩, True.intro⟩
  decide +kernel

theorem step71023 : Forces 13 101 10 [1,3,0,6,0,7,9,0,5,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71024 : Forces 13 101 10 [1,3,0,6,0,7,0,9,5,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129007 : Forces 13 101 11 [1,3,0,6,0,7,0,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129008 : Forces 13 101 11 [1,3,10,6,0,7,0,0,5,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step129009 : Forces 13 101 11 [1,3,0,6,10,7,0,0,5,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129010 : Forces 13 101 11 [1,3,0,6,0,7,10,0,5,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129011 : Forces 13 101 11 [1,3,0,6,0,7,0,10,5,8,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step71025 : Forces 13 101 10 [1,3,0,6,0,7,0,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step129007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129008⟩, True.intro⟩, step129009⟩, True.intro⟩, step129010⟩, step129011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33095 : Forces 13 101 9 [1,3,0,6,0,7,0,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step71020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71021⟩, True.intro⟩, step71022⟩, True.intro⟩, step71023⟩, step71024⟩, True.intro⟩, True.intro⟩, step71025⟩, True.intro⟩
  decide +kernel

theorem step71026 : Forces 13 101 10 [1,3,0,6,0,7,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71027 : Forces 13 101 10 [1,3,9,6,0,7,0,0,5,0,8,2] [] Required := by
  refine priced 9 [(2,p 0x3252924d11ce61a2948),(1,p 0x52944cf1ce61a2948),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step203685 : Forces 13 101 12 [1,3,0,6,9,7,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step203686 : Forces 13 101 12 [1,3,11,6,9,7,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step294412 : Forces 13 101 13 [1,3,0,6,9,7,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294413 : Forces 13 101 13 [1,3,12,6,9,7,11,0,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step372637 : Forces 13 101 14 [1,3,0,6,9,7,11,12,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372638 : Forces 13 101 14 [1,3,13,6,9,7,11,12,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372639 : Forces 13 101 14 [1,3,0,6,9,7,11,12,5,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step294414 : Forces 13 101 13 [1,3,0,6,9,7,11,12,5,0,8,2] [] Required := by
  refine splitGap ?_ step372637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294415 : Forces 13 101 13 [1,3,0,6,9,7,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step203687 : Forces 13 101 12 [1,3,0,6,9,7,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294414⟩, True.intro⟩, step294415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203688 : Forces 13 101 12 [1,3,0,6,9,7,0,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203689 : Forces 13 101 12 [1,3,0,6,9,7,0,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129012 : Forces 13 101 11 [1,3,0,6,9,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203687⟩, step203688⟩, True.intro⟩, step203689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71028 : Forces 13 101 10 [1,3,0,6,9,7,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129012
  decide +kernel

theorem step203690 : Forces 13 101 12 [1,3,0,6,0,7,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step294416 : Forces 13 101 13 [1,3,11,6,0,7,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step294417 : Forces 13 101 13 [1,3,11,6,12,7,9,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step294418 : Forces 13 101 13 [1,3,11,6,0,7,9,12,5,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step294419 : Forces 13 101 13 [1,3,11,6,0,7,9,0,5,12,8,2] [] Required := by
  refine collision 1 4 9 11 20 ?_
  decide +kernel

theorem step203691 : Forces 13 101 12 [1,3,11,6,0,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294417⟩, True.intro⟩, True.intro⟩, step294418⟩, True.intro⟩, step294419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294420 : Forces 13 101 13 [1,3,0,6,11,7,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294421 : Forces 13 101 13 [1,3,12,6,11,7,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294422 : Forces 13 101 13 [1,3,0,6,11,7,9,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294423 : Forces 13 101 13 [1,3,0,6,11,7,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step203692 : Forces 13 101 12 [1,3,0,6,11,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294422⟩, True.intro⟩, step294423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203693 : Forces 13 101 12 [1,3,0,6,0,7,9,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203694 : Forces 13 101 12 [1,3,0,6,0,7,9,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129013 : Forces 13 101 11 [1,3,0,6,0,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203691⟩, True.intro⟩, step203692⟩, True.intro⟩, True.intro⟩, step203693⟩, True.intro⟩, step203694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71029 : Forces 13 101 10 [1,3,0,6,0,7,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129013
  decide +kernel

theorem step203695 : Forces 13 101 12 [1,3,0,6,0,7,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203696 : Forces 13 101 12 [1,3,11,6,0,7,0,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294424 : Forces 13 101 13 [1,3,0,6,11,7,0,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294425 : Forces 13 101 13 [1,3,12,6,11,7,0,9,5,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step372640 : Forces 13 101 14 [1,3,0,6,11,7,12,9,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372641 : Forces 13 101 14 [1,3,13,6,11,7,12,9,5,0,8,2] [] Required := by
  refine collision 1 5 5 9 33 ?_
  decide +kernel

theorem step372642 : Forces 13 101 14 [1,3,0,6,11,7,12,9,5,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step294426 : Forces 13 101 13 [1,3,0,6,11,7,12,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step372640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294427 : Forces 13 101 13 [1,3,0,6,11,7,0,9,5,12,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step203697 : Forces 13 101 12 [1,3,0,6,11,7,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294426⟩, True.intro⟩, True.intro⟩, step294427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294428 : Forces 13 101 13 [1,3,0,6,0,7,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294429 : Forces 13 101 13 [1,3,12,6,0,7,11,9,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step294430 : Forces 13 101 13 [1,3,0,6,12,7,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294431 : Forces 13 101 13 [1,3,0,6,0,7,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step203698 : Forces 13 101 12 [1,3,0,6,0,7,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294429⟩, True.intro⟩, step294430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294432 : Forces 13 101 13 [1,3,0,6,0,7,0,9,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294433 : Forces 13 101 13 [1,3,12,6,0,7,0,9,5,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step294434 : Forces 13 101 13 [1,3,0,6,12,7,0,9,5,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294435 : Forces 13 101 13 [1,3,0,6,0,7,12,9,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203699 : Forces 13 101 12 [1,3,0,6,0,7,0,9,5,11,8,2] [] Required := by
  refine splitGap ?_ step294432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294433⟩, True.intro⟩, step294434⟩, True.intro⟩, step294435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129014 : Forces 13 101 11 [1,3,0,6,0,7,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step203695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203696⟩, True.intro⟩, step203697⟩, True.intro⟩, step203698⟩, True.intro⟩, True.intro⟩, step203699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71030 : Forces 13 101 10 [1,3,0,6,0,7,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129014
  decide +kernel

theorem step203700 : Forces 13 101 12 [1,3,0,6,0,7,0,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203701 : Forces 13 101 12 [1,3,11,6,0,7,0,0,5,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step203702 : Forces 13 101 12 [1,3,0,6,11,7,0,0,5,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step294436 : Forces 13 101 13 [1,3,0,6,0,7,11,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step294437 : Forces 13 101 13 [1,3,12,6,0,7,11,0,5,9,8,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step294438 : Forces 13 101 13 [1,3,0,6,12,7,11,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294439 : Forces 13 101 13 [1,3,0,6,0,7,11,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203703 : Forces 13 101 12 [1,3,0,6,0,7,11,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step294436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294437⟩, True.intro⟩, step294438⟩, True.intro⟩, True.intro⟩, step294439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203704 : Forces 13 101 12 [1,3,0,6,0,7,0,11,5,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129015 : Forces 13 101 11 [1,3,0,6,0,7,0,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step203700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203701⟩, True.intro⟩, step203702⟩, True.intro⟩, step203703⟩, step203704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71031 : Forces 13 101 10 [1,3,0,6,0,7,0,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129015
  decide +kernel

theorem step33096 : Forces 13 101 9 [1,3,0,6,0,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71027⟩, True.intro⟩, step71028⟩, True.intro⟩, step71029⟩, step71030⟩, True.intro⟩, step71031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14646 : Forces 13 101 8 [1,3,0,6,0,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33091⟩, True.intro⟩, step33092⟩, True.intro⟩, step33093⟩, step33094⟩, True.intro⟩, step33095⟩, step33096⟩, True.intro⟩
  decide +kernel

end Pure13L101
