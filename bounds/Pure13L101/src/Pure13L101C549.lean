import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116104 : Forces 13 101 11 [1,3,0,0,6,0,0,8,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step116105 : Forces 13 101 11 [1,3,10,0,6,0,0,8,0,9,2,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step116106 : Forces 13 101 11 [1,3,0,10,6,0,0,8,0,9,2,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step116107 : Forces 13 101 11 [1,3,0,0,6,10,0,8,0,9,2,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step272708 : Forces 13 101 13 [1,3,0,0,6,0,10,8,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step272709 : Forces 13 101 13 [1,3,12,0,6,0,10,8,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step272710 : Forces 13 101 13 [1,3,0,12,6,0,10,8,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step272711 : Forces 13 101 13 [1,3,0,0,6,12,10,8,0,9,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step272712 : Forces 13 101 13 [1,3,0,0,6,0,10,8,12,9,2,5] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step184789 : Forces 13 101 12 [1,3,0,0,6,0,10,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step272708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272709⟩, step272710⟩, True.intro⟩, step272711⟩, True.intro⟩, True.intro⟩, step272712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116108 : Forces 13 101 11 [1,3,0,0,6,0,10,8,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184789
  decide +kernel

theorem step116109 : Forces 13 101 11 [1,3,0,0,6,0,0,8,10,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62795 : Forces 13 101 10 [1,3,0,0,6,0,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step116104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116105⟩, step116106⟩, True.intro⟩, step116107⟩, step116108⟩, True.intro⟩, step116109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62796 : Forces 13 101 10 [1,3,0,0,6,0,0,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step116110 : Forces 13 101 11 [1,3,9,0,6,0,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step116111 : Forces 13 101 11 [1,3,9,10,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step116112 : Forces 13 101 11 [1,3,9,0,6,10,0,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a9444739c2108),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step184790 : Forces 13 101 12 [1,3,9,0,6,0,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step184791 : Forces 13 101 12 [1,3,9,11,6,0,10,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step184792 : Forces 13 101 12 [1,3,9,0,6,11,10,0,8,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409501 : Forces 13 101 15 [1,3,9,0,6,0,10,11,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409502 : Forces 13 101 15 [1,3,9,14,6,0,10,11,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step434584 : Forces 13 101 16 [1,3,9,0,6,14,10,11,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434585 : Forces 13 101 16 [1,3,9,15,6,14,10,11,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step434586 : Forces 13 101 16 [1,3,9,0,6,14,10,11,8,15,2,5] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step409503 : Forces 13 101 15 [1,3,9,0,6,14,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step434584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409504 : Forces 13 101 15 [1,3,9,0,6,0,10,11,8,14,2,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step359974 : Forces 13 101 14 [1,3,9,0,6,0,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step409501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409502⟩, True.intro⟩, step409503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272713 : Forces 13 101 13 [1,3,9,0,6,0,10,11,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step359974
  decide +kernel

theorem step184793 : Forces 13 101 12 [1,3,9,0,6,0,10,11,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step272713
  decide +kernel

theorem step184794 : Forces 13 101 12 [1,3,9,0,6,0,10,0,8,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116113 : Forces 13 101 11 [1,3,9,0,6,0,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184791⟩, True.intro⟩, step184792⟩, True.intro⟩, step184793⟩, True.intro⟩, step184794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116114 : Forces 13 101 11 [1,3,9,0,6,0,0,10,8,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x19314916a41344731468a41852082902),(556,p 0x2d4a1e318c),(2777,p 0x1e318c)] ?_
  decide +kernel

theorem step116115 : Forces 13 101 11 [1,3,9,0,6,0,0,0,8,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62797 : Forces 13 101 10 [1,3,9,0,6,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116111⟩, True.intro⟩, step116112⟩, step116113⟩, step116114⟩, True.intro⟩, step116115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116116 : Forces 13 101 11 [1,3,0,9,6,0,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step116117 : Forces 13 101 11 [1,3,10,9,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step184795 : Forces 13 101 12 [1,3,0,9,6,10,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184796 : Forces 13 101 12 [1,3,11,9,6,10,0,0,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272714 : Forces 13 101 13 [1,3,0,9,6,10,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272715 : Forces 13 101 13 [1,3,12,9,6,10,11,0,8,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step359975 : Forces 13 101 14 [1,3,0,9,6,10,11,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359976 : Forces 13 101 14 [1,3,13,9,6,10,11,12,8,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359977 : Forces 13 101 14 [1,3,0,9,6,10,11,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272716 : Forces 13 101 13 [1,3,0,9,6,10,11,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step359975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272717 : Forces 13 101 13 [1,3,0,9,6,10,11,0,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step184797 : Forces 13 101 12 [1,3,0,9,6,10,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272716⟩, True.intro⟩, step272717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272718 : Forces 13 101 13 [1,3,0,9,6,10,0,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272719 : Forces 13 101 13 [1,3,12,9,6,10,0,11,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step359978 : Forces 13 101 14 [1,3,0,9,6,10,12,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359979 : Forces 13 101 14 [1,3,13,9,6,10,12,11,8,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359980 : Forces 13 101 14 [1,3,0,9,6,10,12,11,8,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272720 : Forces 13 101 13 [1,3,0,9,6,10,12,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step359978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272721 : Forces 13 101 13 [1,3,0,9,6,10,0,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184798 : Forces 13 101 12 [1,3,0,9,6,10,0,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272720⟩, True.intro⟩, True.intro⟩, step272721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272722 : Forces 13 101 13 [1,3,0,9,6,10,0,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step272723 : Forces 13 101 13 [1,3,12,9,6,10,0,0,8,11,2,5] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step409505 : Forces 13 101 15 [1,3,0,9,6,10,12,0,8,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step409506 : Forces 13 101 15 [1,3,14,9,6,10,12,0,8,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409507 : Forces 13 101 15 [1,3,0,9,6,10,12,14,8,11,2,5] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step359981 : Forces 13 101 14 [1,3,0,9,6,10,12,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step409505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272724 : Forces 13 101 13 [1,3,0,9,6,10,12,0,8,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359981
  decide +kernel

theorem step409508 : Forces 13 101 15 [1,3,0,9,6,10,0,12,8,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step409509 : Forces 13 101 15 [1,3,14,9,6,10,0,12,8,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409510 : Forces 13 101 15 [1,3,0,9,6,10,14,12,8,11,2,5] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step359982 : Forces 13 101 14 [1,3,0,9,6,10,0,12,8,11,2,5] [] Required := by
  refine splitGap ?_ step409508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272725 : Forces 13 101 13 [1,3,0,9,6,10,0,12,8,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359982
  decide +kernel

theorem step184799 : Forces 13 101 12 [1,3,0,9,6,10,0,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step272722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272724⟩, step272725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116118 : Forces 13 101 11 [1,3,0,9,6,10,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184797⟩, step184798⟩, True.intro⟩, step184799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184800 : Forces 13 101 12 [1,3,0,9,6,0,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184801 : Forces 13 101 12 [1,3,11,9,6,0,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272726 : Forces 13 101 13 [1,3,0,9,6,11,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272727 : Forces 13 101 13 [1,3,12,9,6,11,10,0,8,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step359983 : Forces 13 101 14 [1,3,0,9,6,11,10,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359984 : Forces 13 101 14 [1,3,13,9,6,11,10,12,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step359985 : Forces 13 101 14 [1,3,0,9,6,11,10,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272728 : Forces 13 101 13 [1,3,0,9,6,11,10,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step359983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272729 : Forces 13 101 13 [1,3,0,9,6,11,10,0,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step184802 : Forces 13 101 12 [1,3,0,9,6,11,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272728⟩, True.intro⟩, step272729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272730 : Forces 13 101 13 [1,3,0,9,6,0,10,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272731 : Forces 13 101 13 [1,3,12,9,6,0,10,11,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step359986 : Forces 13 101 14 [1,3,0,9,6,12,10,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359987 : Forces 13 101 14 [1,3,13,9,6,12,10,11,8,0,2,5] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step359988 : Forces 13 101 14 [1,3,0,9,6,12,10,11,8,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272732 : Forces 13 101 13 [1,3,0,9,6,12,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step359986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272733 : Forces 13 101 13 [1,3,0,9,6,0,10,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184803 : Forces 13 101 12 [1,3,0,9,6,0,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272731⟩, True.intro⟩, True.intro⟩, step272732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272734 : Forces 13 101 13 [1,3,0,9,6,0,10,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272735 : Forces 13 101 13 [1,3,12,9,6,0,10,0,8,11,2,5] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step272736 : Forces 13 101 13 [1,3,0,9,6,12,10,0,8,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step409511 : Forces 13 101 15 [1,3,0,9,6,0,10,12,8,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409512 : Forces 13 101 15 [1,3,14,9,6,0,10,12,8,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409513 : Forces 13 101 15 [1,3,0,9,6,14,10,12,8,11,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step359989 : Forces 13 101 14 [1,3,0,9,6,0,10,12,8,11,2,5] [] Required := by
  refine splitGap ?_ step409511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409512⟩, True.intro⟩, True.intro⟩, step409513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272737 : Forces 13 101 13 [1,3,0,9,6,0,10,12,8,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359989
  decide +kernel

theorem step184804 : Forces 13 101 12 [1,3,0,9,6,0,10,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step272734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272735⟩, True.intro⟩, True.intro⟩, step272736⟩, True.intro⟩, step272737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116119 : Forces 13 101 11 [1,3,0,9,6,0,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184801⟩, True.intro⟩, True.intro⟩, step184802⟩, True.intro⟩, step184803⟩, True.intro⟩, step184804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184805 : Forces 13 101 12 [1,3,0,9,6,0,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184806 : Forces 13 101 12 [1,3,11,9,6,0,0,10,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272738 : Forces 13 101 13 [1,3,0,9,6,11,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272739 : Forces 13 101 13 [1,3,12,9,6,11,0,10,8,0,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step359990 : Forces 13 101 14 [1,3,0,9,6,11,12,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359991 : Forces 13 101 14 [1,3,13,9,6,11,12,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step359992 : Forces 13 101 14 [1,3,0,9,6,11,12,10,8,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272740 : Forces 13 101 13 [1,3,0,9,6,11,12,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step359990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359993 : Forces 13 101 14 [1,3,0,9,6,11,0,10,8,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359994 : Forces 13 101 14 [1,3,13,9,6,11,0,10,8,12,2,5] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step359995 : Forces 13 101 14 [1,3,0,9,6,11,13,10,8,12,2,5] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step272741 : Forces 13 101 13 [1,3,0,9,6,11,0,10,8,12,2,5] [] Required := by
  refine splitGap ?_ step359993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184807 : Forces 13 101 12 [1,3,0,9,6,11,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272740⟩, True.intro⟩, True.intro⟩, step272741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272742 : Forces 13 101 13 [1,3,0,9,6,0,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272743 : Forces 13 101 13 [1,3,12,9,6,0,11,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step272744 : Forces 13 101 13 [1,3,0,9,6,12,11,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step272745 : Forces 13 101 13 [1,3,0,9,6,0,11,10,8,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step184808 : Forces 13 101 12 [1,3,0,9,6,0,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272743⟩, True.intro⟩, True.intro⟩, step272744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184809 : Forces 13 101 12 [1,3,0,9,6,0,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116120 : Forces 13 101 11 [1,3,0,9,6,0,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step184805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184806⟩, True.intro⟩, True.intro⟩, step184807⟩, step184808⟩, True.intro⟩, True.intro⟩, step184809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116121 : Forces 13 101 11 [1,3,0,9,6,0,0,0,8,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step62798 : Forces 13 101 10 [1,3,0,9,6,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116117⟩, True.intro⟩, True.intro⟩, step116118⟩, step116119⟩, step116120⟩, True.intro⟩, step116121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116122 : Forces 13 101 11 [1,3,0,0,6,9,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step184810 : Forces 13 101 12 [1,3,10,0,6,9,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step184811 : Forces 13 101 12 [1,3,10,11,6,9,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step272746 : Forces 13 101 13 [1,3,10,0,6,9,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step272747 : Forces 13 101 13 [1,3,10,12,6,9,11,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step272748 : Forces 13 101 13 [1,3,10,0,6,9,11,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272749 : Forces 13 101 13 [1,3,10,0,6,9,11,0,8,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184812 : Forces 13 101 12 [1,3,10,0,6,9,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272748⟩, True.intro⟩, step272749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272750 : Forces 13 101 13 [1,3,10,0,6,9,0,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step272751 : Forces 13 101 13 [1,3,10,12,6,9,0,11,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445335 : Forces 13 101 17 [1,3,10,0,6,9,12,11,8,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445336 : Forces 13 101 17 [1,3,10,16,6,9,12,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step445337 : Forces 13 101 17 [1,3,10,0,6,9,12,11,8,16,2,5] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434587 : Forces 13 101 16 [1,3,10,0,6,9,12,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step445335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409514 : Forces 13 101 15 [1,3,10,0,6,9,12,11,8,0,2,5] [] Required := by
  refine advance 4 6 ?_ step434587
  decide +kernel

theorem step359996 : Forces 13 101 14 [1,3,10,0,6,9,12,11,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409514
  decide +kernel

theorem step272752 : Forces 13 101 13 [1,3,10,0,6,9,12,11,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step359996
  decide +kernel

theorem step272753 : Forces 13 101 13 [1,3,10,0,6,9,0,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184813 : Forces 13 101 12 [1,3,10,0,6,9,0,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272751⟩, True.intro⟩, True.intro⟩, step272752⟩, True.intro⟩, True.intro⟩, step272753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184814 : Forces 13 101 12 [1,3,10,0,6,9,0,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116123 : Forces 13 101 11 [1,3,10,0,6,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184811⟩, True.intro⟩, True.intro⟩, step184812⟩, step184813⟩, True.intro⟩, step184814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184815 : Forces 13 101 12 [1,3,0,10,6,9,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184816 : Forces 13 101 12 [1,3,11,10,6,9,0,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272754 : Forces 13 101 13 [1,3,0,10,6,9,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272755 : Forces 13 101 13 [1,3,12,10,6,9,11,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step272756 : Forces 13 101 13 [1,3,0,10,6,9,11,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272757 : Forces 13 101 13 [1,3,0,10,6,9,11,0,8,12,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step184817 : Forces 13 101 12 [1,3,0,10,6,9,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272756⟩, True.intro⟩, step272757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272758 : Forces 13 101 13 [1,3,0,10,6,9,0,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272759 : Forces 13 101 13 [1,3,12,10,6,9,0,11,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359997 : Forces 13 101 14 [1,3,0,10,6,9,12,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359998 : Forces 13 101 14 [1,3,13,10,6,9,12,11,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step359999 : Forces 13 101 14 [1,3,0,10,6,9,12,11,8,13,2,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step272760 : Forces 13 101 13 [1,3,0,10,6,9,12,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step359997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272761 : Forces 13 101 13 [1,3,0,10,6,9,0,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184818 : Forces 13 101 12 [1,3,0,10,6,9,0,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272760⟩, True.intro⟩, True.intro⟩, step272761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272762 : Forces 13 101 13 [1,3,0,10,6,9,0,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step272763 : Forces 13 101 13 [1,3,12,10,6,9,0,0,8,11,2,5] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step272764 : Forces 13 101 13 [1,3,0,10,6,9,12,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step409515 : Forces 13 101 15 [1,3,0,10,6,9,0,12,8,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step409516 : Forces 13 101 15 [1,3,14,10,6,9,0,12,8,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409517 : Forces 13 101 15 [1,3,0,10,6,9,14,12,8,11,2,5] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step360000 : Forces 13 101 14 [1,3,0,10,6,9,0,12,8,11,2,5] [] Required := by
  refine splitGap ?_ step409515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272765 : Forces 13 101 13 [1,3,0,10,6,9,0,12,8,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360000
  decide +kernel

theorem step184819 : Forces 13 101 12 [1,3,0,10,6,9,0,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step272762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272764⟩, step272765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116124 : Forces 13 101 11 [1,3,0,10,6,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184817⟩, step184818⟩, True.intro⟩, step184819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184820 : Forces 13 101 12 [1,3,0,0,6,9,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step184821 : Forces 13 101 12 [1,3,11,0,6,9,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272766 : Forces 13 101 13 [1,3,0,11,6,9,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272767 : Forces 13 101 13 [1,3,12,11,6,9,10,0,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step360001 : Forces 13 101 14 [1,3,0,11,6,9,10,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360002 : Forces 13 101 14 [1,3,13,11,6,9,10,12,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step360003 : Forces 13 101 14 [1,3,0,11,6,9,10,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272768 : Forces 13 101 13 [1,3,0,11,6,9,10,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272769 : Forces 13 101 13 [1,3,0,11,6,9,10,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184822 : Forces 13 101 12 [1,3,0,11,6,9,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272768⟩, True.intro⟩, step272769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184823 : Forces 13 101 12 [1,3,0,0,6,9,10,11,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184824 : Forces 13 101 12 [1,3,0,0,6,9,10,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116125 : Forces 13 101 11 [1,3,0,0,6,9,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184821⟩, step184822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184823⟩, True.intro⟩, step184824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184825 : Forces 13 101 12 [1,3,0,0,6,9,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184826 : Forces 13 101 12 [1,3,11,0,6,9,0,10,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272770 : Forces 13 101 13 [1,3,0,11,6,9,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272771 : Forces 13 101 13 [1,3,12,11,6,9,0,10,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step360004 : Forces 13 101 14 [1,3,0,11,6,9,12,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360005 : Forces 13 101 14 [1,3,13,11,6,9,12,10,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step360006 : Forces 13 101 14 [1,3,0,11,6,9,12,10,8,13,2,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step272772 : Forces 13 101 13 [1,3,0,11,6,9,12,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360007 : Forces 13 101 14 [1,3,0,11,6,9,0,10,8,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step360008 : Forces 13 101 14 [1,3,13,11,6,9,0,10,8,12,2,5] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step360009 : Forces 13 101 14 [1,3,0,11,6,9,13,10,8,12,2,5] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step272773 : Forces 13 101 13 [1,3,0,11,6,9,0,10,8,12,2,5] [] Required := by
  refine splitGap ?_ step360007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184827 : Forces 13 101 12 [1,3,0,11,6,9,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272772⟩, True.intro⟩, True.intro⟩, step272773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272774 : Forces 13 101 13 [1,3,0,0,6,9,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272775 : Forces 13 101 13 [1,3,12,0,6,9,11,10,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272776 : Forces 13 101 13 [1,3,0,12,6,9,11,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272777 : Forces 13 101 13 [1,3,0,0,6,9,11,10,8,12,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step184828 : Forces 13 101 12 [1,3,0,0,6,9,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272775⟩, step272776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184829 : Forces 13 101 12 [1,3,0,0,6,9,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116126 : Forces 13 101 11 [1,3,0,0,6,9,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step184825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184826⟩, step184827⟩, True.intro⟩, True.intro⟩, step184828⟩, True.intro⟩, True.intro⟩, step184829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116127 : Forces 13 101 11 [1,3,0,0,6,9,0,0,8,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step62799 : Forces 13 101 10 [1,3,0,0,6,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116123⟩, step116124⟩, True.intro⟩, True.intro⟩, step116125⟩, step116126⟩, True.intro⟩, step116127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116128 : Forces 13 101 11 [1,3,0,0,6,0,9,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step184830 : Forces 13 101 12 [1,3,10,0,6,0,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step184831 : Forces 13 101 12 [1,3,10,11,6,0,9,0,8,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step272778 : Forces 13 101 13 [1,3,10,0,6,11,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step272779 : Forces 13 101 13 [1,3,10,12,6,11,9,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step272780 : Forces 13 101 13 [1,3,10,0,6,11,9,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272781 : Forces 13 101 13 [1,3,10,0,6,11,9,0,8,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184832 : Forces 13 101 12 [1,3,10,0,6,11,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272780⟩, True.intro⟩, step272781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272782 : Forces 13 101 13 [1,3,10,0,6,0,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272783 : Forces 13 101 13 [1,3,10,12,6,0,9,11,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step434588 : Forces 13 101 16 [1,3,10,0,6,12,9,11,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434589 : Forces 13 101 16 [1,3,10,15,6,12,9,11,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step445338 : Forces 13 101 17 [1,3,10,0,6,12,9,11,8,15,2,5] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445339 : Forces 13 101 17 [1,3,10,16,6,12,9,11,8,15,2,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step434590 : Forces 13 101 16 [1,3,10,0,6,12,9,11,8,15,2,5] [] Required := by
  refine splitGap ?_ step445338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409518 : Forces 13 101 15 [1,3,10,0,6,12,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step434588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360010 : Forces 13 101 14 [1,3,10,0,6,12,9,11,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409518
  decide +kernel

theorem step272784 : Forces 13 101 13 [1,3,10,0,6,12,9,11,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360010
  decide +kernel

theorem step272785 : Forces 13 101 13 [1,3,10,0,6,0,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184833 : Forces 13 101 12 [1,3,10,0,6,0,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272783⟩, True.intro⟩, step272784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184834 : Forces 13 101 12 [1,3,10,0,6,0,9,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116129 : Forces 13 101 11 [1,3,10,0,6,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184831⟩, True.intro⟩, step184832⟩, True.intro⟩, step184833⟩, True.intro⟩, step184834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184835 : Forces 13 101 12 [1,3,0,10,6,0,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184836 : Forces 13 101 12 [1,3,11,10,6,0,9,0,8,0,2,5] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step272786 : Forces 13 101 13 [1,3,0,10,6,11,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272787 : Forces 13 101 13 [1,3,12,10,6,11,9,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step272788 : Forces 13 101 13 [1,3,0,10,6,11,9,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272789 : Forces 13 101 13 [1,3,0,10,6,11,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step184837 : Forces 13 101 12 [1,3,0,10,6,11,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272788⟩, True.intro⟩, step272789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272790 : Forces 13 101 13 [1,3,0,10,6,0,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272791 : Forces 13 101 13 [1,3,12,10,6,0,9,11,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272792 : Forces 13 101 13 [1,3,0,10,6,12,9,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272793 : Forces 13 101 13 [1,3,0,10,6,0,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184838 : Forces 13 101 12 [1,3,0,10,6,0,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272791⟩, True.intro⟩, True.intro⟩, step272792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272794 : Forces 13 101 13 [1,3,0,10,6,0,9,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272795 : Forces 13 101 13 [1,3,12,10,6,0,9,0,8,11,2,5] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step272796 : Forces 13 101 13 [1,3,0,10,6,12,9,0,8,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272797 : Forces 13 101 13 [1,3,0,10,6,0,9,12,8,11,2,5] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step184839 : Forces 13 101 12 [1,3,0,10,6,0,9,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step272794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272795⟩, True.intro⟩, True.intro⟩, step272796⟩, True.intro⟩, step272797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116130 : Forces 13 101 11 [1,3,0,10,6,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184836⟩, True.intro⟩, True.intro⟩, step184837⟩, True.intro⟩, step184838⟩, True.intro⟩, step184839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184840 : Forces 13 101 12 [1,3,0,0,6,10,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step272798 : Forces 13 101 13 [1,3,11,0,6,10,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step272799 : Forces 13 101 13 [1,3,11,12,6,10,9,0,8,0,2,5] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step360011 : Forces 13 101 14 [1,3,11,0,6,10,9,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360012 : Forces 13 101 14 [1,3,11,13,6,10,9,12,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360013 : Forces 13 101 14 [1,3,11,0,6,10,9,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272800 : Forces 13 101 13 [1,3,11,0,6,10,9,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272801 : Forces 13 101 13 [1,3,11,0,6,10,9,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184841 : Forces 13 101 12 [1,3,11,0,6,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272800⟩, True.intro⟩, step272801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272802 : Forces 13 101 13 [1,3,0,11,6,10,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272803 : Forces 13 101 13 [1,3,12,11,6,10,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step360014 : Forces 13 101 14 [1,3,0,11,6,10,9,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360015 : Forces 13 101 14 [1,3,13,11,6,10,9,12,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step360016 : Forces 13 101 14 [1,3,0,11,6,10,9,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272804 : Forces 13 101 13 [1,3,0,11,6,10,9,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272805 : Forces 13 101 13 [1,3,0,11,6,10,9,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184842 : Forces 13 101 12 [1,3,0,11,6,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272804⟩, True.intro⟩, step272805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184843 : Forces 13 101 12 [1,3,0,0,6,10,9,11,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184844 : Forces 13 101 12 [1,3,0,0,6,10,9,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116131 : Forces 13 101 11 [1,3,0,0,6,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184841⟩, step184842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184843⟩, True.intro⟩, step184844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184845 : Forces 13 101 12 [1,3,0,0,6,0,9,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step272806 : Forces 13 101 13 [1,3,11,0,6,0,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272807 : Forces 13 101 13 [1,3,11,12,6,0,9,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272808 : Forces 13 101 13 [1,3,11,0,6,12,9,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step272809 : Forces 13 101 13 [1,3,11,0,6,0,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184846 : Forces 13 101 12 [1,3,11,0,6,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272807⟩, True.intro⟩, step272808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272810 : Forces 13 101 13 [1,3,0,11,6,0,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272811 : Forces 13 101 13 [1,3,12,11,6,0,9,10,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step272812 : Forces 13 101 13 [1,3,0,11,6,12,9,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step272813 : Forces 13 101 13 [1,3,0,11,6,0,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184847 : Forces 13 101 12 [1,3,0,11,6,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272811⟩, True.intro⟩, True.intro⟩, step272812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272814 : Forces 13 101 13 [1,3,0,0,6,11,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360017 : Forces 13 101 14 [1,3,12,0,6,11,9,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360018 : Forces 13 101 14 [1,3,12,13,6,11,9,10,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step360019 : Forces 13 101 14 [1,3,12,0,6,11,9,10,8,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272815 : Forces 13 101 13 [1,3,12,0,6,11,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272816 : Forces 13 101 13 [1,3,0,12,6,11,9,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272817 : Forces 13 101 13 [1,3,0,0,6,11,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184848 : Forces 13 101 12 [1,3,0,0,6,11,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272815⟩, step272816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184849 : Forces 13 101 12 [1,3,0,0,6,0,9,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116132 : Forces 13 101 11 [1,3,0,0,6,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step184845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184846⟩, step184847⟩, True.intro⟩, step184848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116133 : Forces 13 101 11 [1,3,0,0,6,0,9,0,8,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62800 : Forces 13 101 10 [1,3,0,0,6,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116129⟩, step116130⟩, True.intro⟩, step116131⟩, True.intro⟩, step116132⟩, True.intro⟩, step116133⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
