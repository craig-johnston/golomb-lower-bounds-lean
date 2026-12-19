import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72551 : Forces 13 101 10 [1,3,0,0,8,6,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step72552 : Forces 13 101 10 [1,3,9,0,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step131704 : Forces 13 101 11 [1,3,0,9,8,6,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step131705 : Forces 13 101 11 [1,3,10,9,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step207083 : Forces 13 101 12 [1,3,0,9,8,6,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207084 : Forces 13 101 12 [1,3,11,9,8,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step298715 : Forces 13 101 13 [1,3,0,9,8,6,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298716 : Forces 13 101 13 [1,3,12,9,8,6,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step298717 : Forces 13 101 13 [1,3,0,9,8,6,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step298718 : Forces 13 101 13 [1,3,0,9,8,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207085 : Forces 13 101 12 [1,3,0,9,8,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298717⟩, step298718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298719 : Forces 13 101 13 [1,3,0,9,8,6,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298720 : Forces 13 101 13 [1,3,12,9,8,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step298721 : Forces 13 101 13 [1,3,0,9,8,6,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step298722 : Forces 13 101 13 [1,3,0,9,8,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207086 : Forces 13 101 12 [1,3,0,9,8,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298721⟩, True.intro⟩, step298722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207087 : Forces 13 101 12 [1,3,0,9,8,6,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131706 : Forces 13 101 11 [1,3,0,9,8,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207085⟩, step207086⟩, step207087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207088 : Forces 13 101 12 [1,3,0,9,8,6,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207089 : Forces 13 101 12 [1,3,11,9,8,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step207090 : Forces 13 101 12 [1,3,0,9,8,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298723 : Forces 13 101 13 [1,3,0,9,8,6,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298724 : Forces 13 101 13 [1,3,12,9,8,6,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374900 : Forces 13 101 14 [1,3,0,9,8,6,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374901 : Forces 13 101 14 [1,3,13,9,8,6,12,10,11,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step374902 : Forces 13 101 14 [1,3,0,9,8,6,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step298725 : Forces 13 101 13 [1,3,0,9,8,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298726 : Forces 13 101 13 [1,3,0,9,8,6,0,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207091 : Forces 13 101 12 [1,3,0,9,8,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298725⟩, True.intro⟩, True.intro⟩, step298726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298727 : Forces 13 101 13 [1,3,0,9,8,6,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298728 : Forces 13 101 13 [1,3,12,9,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298729 : Forces 13 101 13 [1,3,0,9,8,6,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step298730 : Forces 13 101 13 [1,3,0,9,8,6,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step207092 : Forces 13 101 12 [1,3,0,9,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step298727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298729⟩, True.intro⟩, step298730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131707 : Forces 13 101 11 [1,3,0,9,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207090⟩, True.intro⟩, step207091⟩, step207092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207093 : Forces 13 101 12 [1,3,0,9,8,6,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step207094 : Forces 13 101 12 [1,3,11,9,8,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step207095 : Forces 13 101 12 [1,3,0,9,8,6,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298731 : Forces 13 101 13 [1,3,0,9,8,6,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298732 : Forces 13 101 13 [1,3,12,9,8,6,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step298733 : Forces 13 101 13 [1,3,0,9,8,6,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step298734 : Forces 13 101 13 [1,3,0,9,8,6,0,11,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207096 : Forces 13 101 12 [1,3,0,9,8,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298733⟩, True.intro⟩, True.intro⟩, step298734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298735 : Forces 13 101 13 [1,3,0,9,8,6,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step298736 : Forces 13 101 13 [1,3,12,9,8,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298737 : Forces 13 101 13 [1,3,0,9,8,6,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step374903 : Forces 13 101 14 [1,3,0,9,8,6,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374904 : Forces 13 101 14 [1,3,13,9,8,6,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step437682 : Forces 13 101 16 [1,3,0,9,8,6,13,12,10,11,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step437683 : Forces 13 101 16 [1,3,15,9,8,6,13,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step416941 : Forces 13 101 15 [1,3,0,9,8,6,13,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step437682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374905 : Forces 13 101 14 [1,3,0,9,8,6,13,12,10,11,5,2] [] Required := by
  refine advance 4 6 ?_ step416941
  decide +kernel

theorem step298738 : Forces 13 101 13 [1,3,0,9,8,6,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207097 : Forces 13 101 12 [1,3,0,9,8,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298737⟩, step298738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131708 : Forces 13 101 11 [1,3,0,9,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207095⟩, step207096⟩, True.intro⟩, step207097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131709 : Forces 13 101 11 [1,3,0,9,8,6,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72553 : Forces 13 101 10 [1,3,0,9,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131706⟩, step131707⟩, step131708⟩, step131709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131710 : Forces 13 101 11 [1,3,0,0,8,6,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step131711 : Forces 13 101 11 [1,3,10,0,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step207098 : Forces 13 101 12 [1,3,0,10,8,6,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207099 : Forces 13 101 12 [1,3,11,10,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step298739 : Forces 13 101 13 [1,3,0,10,8,6,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298740 : Forces 13 101 13 [1,3,12,10,8,6,9,11,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step298741 : Forces 13 101 13 [1,3,0,10,8,6,9,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step374906 : Forces 13 101 14 [1,3,0,10,8,6,9,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374907 : Forces 13 101 14 [1,3,13,10,8,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374908 : Forces 13 101 14 [1,3,0,10,8,6,9,11,13,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step298742 : Forces 13 101 13 [1,3,0,10,8,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step374906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207100 : Forces 13 101 12 [1,3,0,10,8,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298741⟩, step298742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298743 : Forces 13 101 13 [1,3,0,10,8,6,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298744 : Forces 13 101 13 [1,3,12,10,8,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step298745 : Forces 13 101 13 [1,3,0,10,8,6,9,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298746 : Forces 13 101 13 [1,3,0,10,8,6,9,0,11,12,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step207101 : Forces 13 101 12 [1,3,0,10,8,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298745⟩, True.intro⟩, step298746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207102 : Forces 13 101 12 [1,3,0,10,8,6,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131712 : Forces 13 101 11 [1,3,0,10,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207100⟩, step207101⟩, step207102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207103 : Forces 13 101 12 [1,3,0,0,8,6,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207104 : Forces 13 101 12 [1,3,11,0,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step207105 : Forces 13 101 12 [1,3,0,11,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step298747 : Forces 13 101 13 [1,3,0,0,8,6,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298748 : Forces 13 101 13 [1,3,12,0,8,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step374909 : Forces 13 101 14 [1,3,0,12,8,6,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374910 : Forces 13 101 14 [1,3,13,12,8,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step374911 : Forces 13 101 14 [1,3,0,12,8,6,9,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298749 : Forces 13 101 13 [1,3,0,12,8,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298750 : Forces 13 101 13 [1,3,0,0,8,6,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207106 : Forces 13 101 12 [1,3,0,0,8,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298748⟩, step298749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298751 : Forces 13 101 13 [1,3,0,0,8,6,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298752 : Forces 13 101 13 [1,3,12,0,8,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step374912 : Forces 13 101 14 [1,3,0,12,8,6,9,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374913 : Forces 13 101 14 [1,3,13,12,8,6,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374914 : Forces 13 101 14 [1,3,0,12,8,6,9,10,13,11,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298753 : Forces 13 101 13 [1,3,0,12,8,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step374912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298754 : Forces 13 101 13 [1,3,0,0,8,6,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step207107 : Forces 13 101 12 [1,3,0,0,8,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step298751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298752⟩, step298753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131713 : Forces 13 101 11 [1,3,0,0,8,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207104⟩, step207105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207106⟩, step207107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207108 : Forces 13 101 12 [1,3,0,0,8,6,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207109 : Forces 13 101 12 [1,3,11,0,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step298755 : Forces 13 101 13 [1,3,0,11,8,6,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298756 : Forces 13 101 13 [1,3,12,11,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step374915 : Forces 13 101 14 [1,3,0,11,8,6,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374916 : Forces 13 101 14 [1,3,13,11,8,6,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step374917 : Forces 13 101 14 [1,3,0,11,8,6,9,12,10,13,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step298757 : Forces 13 101 13 [1,3,0,11,8,6,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step374915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298758 : Forces 13 101 13 [1,3,0,11,8,6,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207110 : Forces 13 101 12 [1,3,0,11,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step298755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298757⟩, True.intro⟩, step298758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298759 : Forces 13 101 13 [1,3,0,0,8,6,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298760 : Forces 13 101 13 [1,3,12,0,8,6,9,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step298761 : Forces 13 101 13 [1,3,0,12,8,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step374918 : Forces 13 101 14 [1,3,0,0,8,6,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step374919 : Forces 13 101 14 [1,3,13,0,8,6,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374920 : Forces 13 101 14 [1,3,0,13,8,6,9,11,10,12,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step298762 : Forces 13 101 13 [1,3,0,0,8,6,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step374918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374919⟩, step374920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207111 : Forces 13 101 12 [1,3,0,0,8,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298760⟩, step298761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298763 : Forces 13 101 13 [1,3,0,0,8,6,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step298764 : Forces 13 101 13 [1,3,12,0,8,6,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298765 : Forces 13 101 13 [1,3,0,12,8,6,9,0,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step298766 : Forces 13 101 13 [1,3,0,0,8,6,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step207112 : Forces 13 101 12 [1,3,0,0,8,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298764⟩, step298765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131714 : Forces 13 101 11 [1,3,0,0,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207109⟩, step207110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207111⟩, True.intro⟩, step207112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131715 : Forces 13 101 11 [1,3,0,0,8,6,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72554 : Forces 13 101 10 [1,3,0,0,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131711⟩, step131712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131713⟩, step131714⟩, step131715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131716 : Forces 13 101 11 [1,3,0,0,8,6,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step131717 : Forces 13 101 11 [1,3,10,0,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step207113 : Forces 13 101 12 [1,3,0,10,8,6,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207114 : Forces 13 101 12 [1,3,11,10,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298767 : Forces 13 101 13 [1,3,0,10,8,6,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298768 : Forces 13 101 13 [1,3,12,10,8,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step374921 : Forces 13 101 14 [1,3,0,10,8,6,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374922 : Forces 13 101 14 [1,3,13,10,8,6,11,9,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step374923 : Forces 13 101 14 [1,3,0,10,8,6,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298769 : Forces 13 101 13 [1,3,0,10,8,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step374921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298770 : Forces 13 101 13 [1,3,0,10,8,6,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207115 : Forces 13 101 12 [1,3,0,10,8,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298769⟩, step298770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298771 : Forces 13 101 13 [1,3,0,10,8,6,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298772 : Forces 13 101 13 [1,3,12,10,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step298773 : Forces 13 101 13 [1,3,0,10,8,6,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step374924 : Forces 13 101 14 [1,3,0,10,8,6,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374925 : Forces 13 101 14 [1,3,13,10,8,6,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374926 : Forces 13 101 14 [1,3,0,10,8,6,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step298774 : Forces 13 101 13 [1,3,0,10,8,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step374924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207116 : Forces 13 101 12 [1,3,0,10,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298773⟩, True.intro⟩, True.intro⟩, step298774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207117 : Forces 13 101 12 [1,3,0,10,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131718 : Forces 13 101 11 [1,3,0,10,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207115⟩, True.intro⟩, step207116⟩, step207117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207118 : Forces 13 101 12 [1,3,0,0,8,6,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207119 : Forces 13 101 12 [1,3,11,0,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step207120 : Forces 13 101 12 [1,3,0,11,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step298775 : Forces 13 101 13 [1,3,0,0,8,6,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298776 : Forces 13 101 13 [1,3,12,0,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step298777 : Forces 13 101 13 [1,3,0,12,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298778 : Forces 13 101 13 [1,3,0,0,8,6,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207121 : Forces 13 101 12 [1,3,0,0,8,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298776⟩, step298777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207122 : Forces 13 101 12 [1,3,0,0,8,6,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131719 : Forces 13 101 11 [1,3,0,0,8,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207119⟩, step207120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207121⟩, step207122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207123 : Forces 13 101 12 [1,3,0,0,8,6,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step207124 : Forces 13 101 12 [1,3,11,0,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step207125 : Forces 13 101 12 [1,3,0,11,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step298779 : Forces 13 101 13 [1,3,0,0,8,6,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374927 : Forces 13 101 14 [1,3,12,0,8,6,11,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374928 : Forces 13 101 14 [1,3,12,13,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step374929 : Forces 13 101 14 [1,3,12,0,8,6,11,9,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298780 : Forces 13 101 13 [1,3,12,0,8,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step374927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298781 : Forces 13 101 13 [1,3,0,12,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step298782 : Forces 13 101 13 [1,3,0,0,8,6,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207126 : Forces 13 101 12 [1,3,0,0,8,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step298779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298780⟩, step298781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298783 : Forces 13 101 13 [1,3,0,0,8,6,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298784 : Forces 13 101 13 [1,3,12,0,8,6,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298785 : Forces 13 101 13 [1,3,0,12,8,6,0,9,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step298786 : Forces 13 101 13 [1,3,0,0,8,6,12,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207127 : Forces 13 101 12 [1,3,0,0,8,6,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step298783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298784⟩, step298785⟩, True.intro⟩, True.intro⟩, step298786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131720 : Forces 13 101 11 [1,3,0,0,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step207123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207124⟩, step207125⟩, True.intro⟩, True.intro⟩, step207126⟩, True.intro⟩, True.intro⟩, step207127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207128 : Forces 13 101 12 [1,3,0,0,8,6,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step207129 : Forces 13 101 12 [1,3,11,0,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step298787 : Forces 13 101 13 [1,3,0,11,8,6,0,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298788 : Forces 13 101 13 [1,3,12,11,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374930 : Forces 13 101 14 [1,3,0,11,8,6,12,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374931 : Forces 13 101 14 [1,3,13,11,8,6,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374932 : Forces 13 101 14 [1,3,0,11,8,6,12,9,13,10,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step298789 : Forces 13 101 13 [1,3,0,11,8,6,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step374930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374933 : Forces 13 101 14 [1,3,0,11,8,6,0,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374934 : Forces 13 101 14 [1,3,13,11,8,6,0,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374935 : Forces 13 101 14 [1,3,0,11,8,6,13,9,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step298790 : Forces 13 101 13 [1,3,0,11,8,6,0,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step374933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207130 : Forces 13 101 12 [1,3,0,11,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step298787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298789⟩, True.intro⟩, step298790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207131 : Forces 13 101 12 [1,3,0,0,8,6,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step298791 : Forces 13 101 13 [1,3,0,0,8,6,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298792 : Forces 13 101 13 [1,3,12,0,8,6,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298793 : Forces 13 101 13 [1,3,0,12,8,6,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step298794 : Forces 13 101 13 [1,3,0,0,8,6,12,9,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step207132 : Forces 13 101 12 [1,3,0,0,8,6,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step298791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298792⟩, step298793⟩, True.intro⟩, True.intro⟩, step298794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131721 : Forces 13 101 11 [1,3,0,0,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step207128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207129⟩, step207130⟩, True.intro⟩, True.intro⟩, step207131⟩, True.intro⟩, step207132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72555 : Forces 13 101 10 [1,3,0,0,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131717⟩, step131718⟩, True.intro⟩, True.intro⟩, step131719⟩, True.intro⟩, step131720⟩, step131721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131722 : Forces 13 101 11 [1,3,0,0,8,6,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step131723 : Forces 13 101 11 [1,3,10,0,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step207133 : Forces 13 101 12 [1,3,0,10,8,6,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step207134 : Forces 13 101 12 [1,3,11,10,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298795 : Forces 13 101 13 [1,3,0,10,8,6,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298796 : Forces 13 101 13 [1,3,12,10,8,6,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step374936 : Forces 13 101 14 [1,3,0,10,8,6,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374937 : Forces 13 101 14 [1,3,13,10,8,6,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step374938 : Forces 13 101 14 [1,3,0,10,8,6,11,12,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298797 : Forces 13 101 13 [1,3,0,10,8,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298798 : Forces 13 101 13 [1,3,0,10,8,6,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207135 : Forces 13 101 12 [1,3,0,10,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298797⟩, True.intro⟩, step298798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298799 : Forces 13 101 13 [1,3,0,10,8,6,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298800 : Forces 13 101 13 [1,3,12,10,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step298801 : Forces 13 101 13 [1,3,0,10,8,6,12,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step374939 : Forces 13 101 14 [1,3,0,10,8,6,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374940 : Forces 13 101 14 [1,3,13,10,8,6,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374941 : Forces 13 101 14 [1,3,0,10,8,6,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step298802 : Forces 13 101 13 [1,3,0,10,8,6,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step374939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207136 : Forces 13 101 12 [1,3,0,10,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298801⟩, True.intro⟩, True.intro⟩, step298802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207137 : Forces 13 101 12 [1,3,0,10,8,6,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131724 : Forces 13 101 11 [1,3,0,10,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207135⟩, step207136⟩, True.intro⟩, step207137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207138 : Forces 13 101 12 [1,3,0,0,8,6,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207139 : Forces 13 101 12 [1,3,11,0,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298803 : Forces 13 101 13 [1,3,0,11,8,6,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298804 : Forces 13 101 13 [1,3,12,11,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step374942 : Forces 13 101 14 [1,3,0,11,8,6,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374943 : Forces 13 101 14 [1,3,13,11,8,6,10,12,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step374944 : Forces 13 101 14 [1,3,0,11,8,6,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step298805 : Forces 13 101 13 [1,3,0,11,8,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298806 : Forces 13 101 13 [1,3,0,11,8,6,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207140 : Forces 13 101 12 [1,3,0,11,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298805⟩, True.intro⟩, step298806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298807 : Forces 13 101 13 [1,3,0,0,8,6,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298808 : Forces 13 101 13 [1,3,12,0,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step298809 : Forces 13 101 13 [1,3,0,12,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298810 : Forces 13 101 13 [1,3,0,0,8,6,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step207141 : Forces 13 101 12 [1,3,0,0,8,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298808⟩, step298809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207142 : Forces 13 101 12 [1,3,0,0,8,6,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131725 : Forces 13 101 11 [1,3,0,0,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207139⟩, step207140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207141⟩, True.intro⟩, step207142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207143 : Forces 13 101 12 [1,3,0,0,8,6,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step207144 : Forces 13 101 12 [1,3,11,0,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step207145 : Forces 13 101 12 [1,3,0,11,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step298811 : Forces 13 101 13 [1,3,0,0,8,6,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374945 : Forces 13 101 14 [1,3,12,0,8,6,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374946 : Forces 13 101 14 [1,3,12,13,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step374947 : Forces 13 101 14 [1,3,12,0,8,6,11,10,9,13,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step298812 : Forces 13 101 13 [1,3,12,0,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374948 : Forces 13 101 14 [1,3,0,12,8,6,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374949 : Forces 13 101 14 [1,3,13,12,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step374950 : Forces 13 101 14 [1,3,0,12,8,6,11,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298813 : Forces 13 101 13 [1,3,0,12,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298814 : Forces 13 101 13 [1,3,0,0,8,6,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207146 : Forces 13 101 12 [1,3,0,0,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298812⟩, step298813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298815 : Forces 13 101 13 [1,3,0,0,8,6,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298816 : Forces 13 101 13 [1,3,12,0,8,6,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298817 : Forces 13 101 13 [1,3,0,12,8,6,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step298818 : Forces 13 101 13 [1,3,0,0,8,6,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207147 : Forces 13 101 12 [1,3,0,0,8,6,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step298815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298816⟩, step298817⟩, True.intro⟩, True.intro⟩, step298818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131726 : Forces 13 101 11 [1,3,0,0,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step207143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207144⟩, step207145⟩, True.intro⟩, True.intro⟩, step207146⟩, True.intro⟩, True.intro⟩, step207147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207148 : Forces 13 101 12 [1,3,0,0,8,6,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step207149 : Forces 13 101 12 [1,3,11,0,8,6,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207150 : Forces 13 101 12 [1,3,0,11,8,6,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step207151 : Forces 13 101 12 [1,3,0,0,8,6,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step298819 : Forces 13 101 13 [1,3,0,0,8,6,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298820 : Forces 13 101 13 [1,3,12,0,8,6,0,11,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298821 : Forces 13 101 13 [1,3,0,12,8,6,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step298822 : Forces 13 101 13 [1,3,0,0,8,6,12,11,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step207152 : Forces 13 101 12 [1,3,0,0,8,6,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step298819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298820⟩, step298821⟩, True.intro⟩, True.intro⟩, step298822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131727 : Forces 13 101 11 [1,3,0,0,8,6,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step207148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207149⟩, step207150⟩, True.intro⟩, True.intro⟩, step207151⟩, step207152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72556 : Forces 13 101 10 [1,3,0,0,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131723⟩, step131724⟩, True.intro⟩, True.intro⟩, step131725⟩, step131726⟩, True.intro⟩, step131727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72557 : Forces 13 101 10 [1,3,0,0,8,6,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33651 : Forces 13 101 9 [1,3,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72552⟩, step72553⟩, True.intro⟩, True.intro⟩, step72554⟩, step72555⟩, step72556⟩, step72557⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
