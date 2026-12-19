import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31974 : Forces 13 101 9 [1,3,0,0,5,6,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step31975 : Forces 13 101 9 [1,3,8,0,5,6,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step31976 : Forces 13 101 9 [1,3,0,8,5,6,0,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32caa990730839439c834518828c2),(2,p 0x2a9a239ce),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step124189 : Forces 13 101 11 [1,3,0,0,5,6,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step124190 : Forces 13 101 11 [1,3,10,0,5,6,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step124191 : Forces 13 101 11 [1,3,0,10,5,6,8,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb29928388418420a34518828c2),(4,p 0xaa64210)] ?_
  decide +kernel

theorem step287760 : Forces 13 101 13 [1,3,0,0,5,6,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step287761 : Forces 13 101 13 [1,3,12,0,5,6,8,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x5494a42908)] ?_
  decide +kernel

theorem step367791 : Forces 13 101 14 [1,3,0,12,5,6,8,10,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367792 : Forces 13 101 14 [1,3,13,12,5,6,8,10,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step367793 : Forces 13 101 14 [1,3,0,12,5,6,8,10,13,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step367794 : Forces 13 101 14 [1,3,0,12,5,6,8,10,0,13,7,2] [] Required := by
  refine priced 3 [(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step287762 : Forces 13 101 13 [1,3,0,12,5,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step367791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367793⟩, step367794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367795 : Forces 13 101 14 [1,3,0,0,5,6,8,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step367796 : Forces 13 101 14 [1,3,13,0,5,6,8,10,12,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step367797 : Forces 13 101 14 [1,3,0,13,5,6,8,10,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step367798 : Forces 13 101 14 [1,3,0,0,5,6,8,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287763 : Forces 13 101 13 [1,3,0,0,5,6,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step367795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367796⟩, step367797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287764 : Forces 13 101 13 [1,3,0,0,5,6,8,10,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step198040 : Forces 13 101 12 [1,3,0,0,5,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step287760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287761⟩, step287762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287763⟩, step287764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124192 : Forces 13 101 11 [1,3,0,0,5,6,8,10,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198040
  decide +kernel

theorem step287765 : Forces 13 101 13 [1,3,0,0,5,6,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step287766 : Forces 13 101 13 [1,3,12,0,5,6,8,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step367799 : Forces 13 101 14 [1,3,0,12,5,6,8,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367800 : Forces 13 101 14 [1,3,13,12,5,6,8,0,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step367801 : Forces 13 101 14 [1,3,0,12,5,6,8,13,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step367802 : Forces 13 101 14 [1,3,0,12,5,6,8,0,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step287767 : Forces 13 101 13 [1,3,0,12,5,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step367799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367801⟩, True.intro⟩, step367802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367803 : Forces 13 101 14 [1,3,0,0,5,6,8,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step436188 : Forces 13 101 16 [1,3,13,0,5,6,8,12,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436189 : Forces 13 101 16 [1,3,13,15,5,6,8,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step436190 : Forces 13 101 16 [1,3,13,0,5,6,8,12,10,15,7,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step413545 : Forces 13 101 15 [1,3,13,0,5,6,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step436188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367804 : Forces 13 101 14 [1,3,13,0,5,6,8,12,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step413545
  decide +kernel

theorem step436191 : Forces 13 101 16 [1,3,0,13,5,6,8,12,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436192 : Forces 13 101 16 [1,3,15,13,5,6,8,12,10,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step436193 : Forces 13 101 16 [1,3,0,13,5,6,8,12,10,15,7,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step413546 : Forces 13 101 15 [1,3,0,13,5,6,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step436191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367805 : Forces 13 101 14 [1,3,0,13,5,6,8,12,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step413546
  decide +kernel

theorem step367806 : Forces 13 101 14 [1,3,0,0,5,6,8,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287768 : Forces 13 101 13 [1,3,0,0,5,6,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step367803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367804⟩, step367805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287769 : Forces 13 101 13 [1,3,0,0,5,6,8,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step198041 : Forces 13 101 12 [1,3,0,0,5,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step287765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287766⟩, step287767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287768⟩, True.intro⟩, step287769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124193 : Forces 13 101 11 [1,3,0,0,5,6,8,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198041
  decide +kernel

theorem step124194 : Forces 13 101 11 [1,3,0,0,5,6,8,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step67951 : Forces 13 101 10 [1,3,0,0,5,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step124189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124190⟩, step124191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124192⟩, step124193⟩, step124194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31977 : Forces 13 101 9 [1,3,0,0,5,6,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67951
  decide +kernel

theorem step124195 : Forces 13 101 11 [1,3,0,0,5,6,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step124196 : Forces 13 101 11 [1,3,10,0,5,6,0,8,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step287770 : Forces 13 101 13 [1,3,0,10,5,6,0,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287771 : Forces 13 101 13 [1,3,12,10,5,6,0,8,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step287772 : Forces 13 101 13 [1,3,0,10,5,6,12,8,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step287773 : Forces 13 101 13 [1,3,0,10,5,6,0,8,12,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step287774 : Forces 13 101 13 [1,3,0,10,5,6,0,8,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step198042 : Forces 13 101 12 [1,3,0,10,5,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step287770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287772⟩, True.intro⟩, step287773⟩, step287774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124197 : Forces 13 101 11 [1,3,0,10,5,6,0,8,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198042
  decide +kernel

theorem step287775 : Forces 13 101 13 [1,3,0,0,5,6,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step287776 : Forces 13 101 13 [1,3,12,0,5,6,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step367807 : Forces 13 101 14 [1,3,0,12,5,6,10,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367808 : Forces 13 101 14 [1,3,13,12,5,6,10,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step367809 : Forces 13 101 14 [1,3,0,12,5,6,10,8,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step413547 : Forces 13 101 15 [1,3,0,12,5,6,10,8,0,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413548 : Forces 13 101 15 [1,3,14,12,5,6,10,8,0,13,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413549 : Forces 13 101 15 [1,3,0,12,5,6,10,8,14,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step367810 : Forces 13 101 14 [1,3,0,12,5,6,10,8,0,13,7,2] [] Required := by
  refine splitGap ?_ step413547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287777 : Forces 13 101 13 [1,3,0,12,5,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step367807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367809⟩, step367810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367811 : Forces 13 101 14 [1,3,0,0,5,6,10,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step367812 : Forces 13 101 14 [1,3,13,0,5,6,10,8,12,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step367813 : Forces 13 101 14 [1,3,0,13,5,6,10,8,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step367814 : Forces 13 101 14 [1,3,0,0,5,6,10,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step287778 : Forces 13 101 13 [1,3,0,0,5,6,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step367811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367812⟩, step367813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287779 : Forces 13 101 13 [1,3,0,0,5,6,10,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step198043 : Forces 13 101 12 [1,3,0,0,5,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step287775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287776⟩, step287777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287778⟩, step287779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124198 : Forces 13 101 11 [1,3,0,0,5,6,10,8,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198043
  decide +kernel

theorem step287780 : Forces 13 101 13 [1,3,0,0,5,6,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step367815 : Forces 13 101 14 [1,3,12,0,5,6,0,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step367816 : Forces 13 101 14 [1,3,12,13,5,6,0,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step413550 : Forces 13 101 15 [1,3,12,0,5,6,13,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413551 : Forces 13 101 15 [1,3,12,14,5,6,13,8,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step413552 : Forces 13 101 15 [1,3,12,0,5,6,13,8,10,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step367817 : Forces 13 101 14 [1,3,12,0,5,6,13,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step413550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413553 : Forces 13 101 15 [1,3,12,0,5,6,0,8,10,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413554 : Forces 13 101 15 [1,3,12,14,5,6,0,8,10,13,7,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step413555 : Forces 13 101 15 [1,3,12,0,5,6,14,8,10,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step367818 : Forces 13 101 14 [1,3,12,0,5,6,0,8,10,13,7,2] [] Required := by
  refine splitGap ?_ step413553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413554⟩, True.intro⟩, True.intro⟩, step413555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287781 : Forces 13 101 13 [1,3,12,0,5,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step367815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367816⟩, True.intro⟩, True.intro⟩, step367817⟩, True.intro⟩, True.intro⟩, step367818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367819 : Forces 13 101 14 [1,3,0,12,5,6,0,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367820 : Forces 13 101 14 [1,3,13,12,5,6,0,8,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step413556 : Forces 13 101 15 [1,3,0,12,5,6,13,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413557 : Forces 13 101 15 [1,3,14,12,5,6,13,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413558 : Forces 13 101 15 [1,3,0,12,5,6,13,8,10,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step367821 : Forces 13 101 14 [1,3,0,12,5,6,13,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step413556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367822 : Forces 13 101 14 [1,3,0,12,5,6,0,8,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step287782 : Forces 13 101 13 [1,3,0,12,5,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step367819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367821⟩, True.intro⟩, True.intro⟩, step367822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287783 : Forces 13 101 13 [1,3,0,0,5,6,12,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step367823 : Forces 13 101 14 [1,3,0,0,5,6,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step413559 : Forces 13 101 15 [1,3,13,0,5,6,0,8,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413560 : Forces 13 101 15 [1,3,13,14,5,6,0,8,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413561 : Forces 13 101 15 [1,3,13,0,5,6,14,8,10,12,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step367824 : Forces 13 101 14 [1,3,13,0,5,6,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step413559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413560⟩, True.intro⟩, True.intro⟩, step413561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367825 : Forces 13 101 14 [1,3,0,13,5,6,0,8,10,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step367826 : Forces 13 101 14 [1,3,0,0,5,6,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287784 : Forces 13 101 13 [1,3,0,0,5,6,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step367823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367824⟩, step367825⟩, True.intro⟩, True.intro⟩, step367826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198044 : Forces 13 101 12 [1,3,0,0,5,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step287780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287781⟩, step287782⟩, True.intro⟩, True.intro⟩, step287783⟩, True.intro⟩, True.intro⟩, step287784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124199 : Forces 13 101 11 [1,3,0,0,5,6,0,8,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198044
  decide +kernel

theorem step287785 : Forces 13 101 13 [1,3,0,0,5,6,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step367827 : Forces 13 101 14 [1,3,12,0,5,6,0,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step367828 : Forces 13 101 14 [1,3,12,13,5,6,0,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step367829 : Forces 13 101 14 [1,3,12,0,5,6,13,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step413562 : Forces 13 101 15 [1,3,12,0,5,6,0,8,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413563 : Forces 13 101 15 [1,3,12,14,5,6,0,8,13,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step450595 : Forces 13 101 19 [1,3,12,0,5,6,14,8,13,10,7,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450596 : Forces 13 101 19 [1,3,12,18,5,6,14,8,13,10,7,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step449611 : Forces 13 101 18 [1,3,12,0,5,6,14,8,13,10,7,2] [] Required := by
  refine splitGap ?_ step450595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445867 : Forces 13 101 17 [1,3,12,0,5,6,14,8,13,10,7,2] [] Required := by
  refine advance 9 11 ?_ step449611
  decide +kernel

theorem step436194 : Forces 13 101 16 [1,3,12,0,5,6,14,8,13,10,7,2] [] Required := by
  refine advance 0 3 ?_ step445867
  decide +kernel

theorem step413564 : Forces 13 101 15 [1,3,12,0,5,6,14,8,13,10,7,2] [] Required := by
  refine advance 1 3 ?_ step436194
  decide +kernel

theorem step367830 : Forces 13 101 14 [1,3,12,0,5,6,0,8,13,10,7,2] [] Required := by
  refine splitGap ?_ step413562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413563⟩, True.intro⟩, True.intro⟩, step413564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287786 : Forces 13 101 13 [1,3,12,0,5,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step367827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367828⟩, True.intro⟩, True.intro⟩, step367829⟩, True.intro⟩, step367830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287787 : Forces 13 101 13 [1,3,0,12,5,6,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step367831 : Forces 13 101 14 [1,3,0,0,5,6,12,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step367832 : Forces 13 101 14 [1,3,13,0,5,6,12,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367833 : Forces 13 101 14 [1,3,0,13,5,6,12,8,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step367834 : Forces 13 101 14 [1,3,0,0,5,6,12,8,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step287788 : Forces 13 101 13 [1,3,0,0,5,6,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step367831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367832⟩, step367833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367835 : Forces 13 101 14 [1,3,0,0,5,6,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367836 : Forces 13 101 14 [1,3,13,0,5,6,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step413565 : Forces 13 101 15 [1,3,0,13,5,6,0,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413566 : Forces 13 101 15 [1,3,14,13,5,6,0,8,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413567 : Forces 13 101 15 [1,3,0,13,5,6,14,8,12,10,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step367837 : Forces 13 101 14 [1,3,0,13,5,6,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step413565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367838 : Forces 13 101 14 [1,3,0,0,5,6,13,8,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step287789 : Forces 13 101 13 [1,3,0,0,5,6,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step367835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367836⟩, step367837⟩, True.intro⟩, True.intro⟩, step367838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198045 : Forces 13 101 12 [1,3,0,0,5,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step287785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287786⟩, step287787⟩, True.intro⟩, True.intro⟩, step287788⟩, True.intro⟩, step287789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124200 : Forces 13 101 11 [1,3,0,0,5,6,0,8,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step198045
  decide +kernel

theorem step67952 : Forces 13 101 10 [1,3,0,0,5,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step124195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124196⟩, step124197⟩, True.intro⟩, True.intro⟩, step124198⟩, True.intro⟩, step124199⟩, step124200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31978 : Forces 13 101 9 [1,3,0,0,5,6,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67952
  decide +kernel

theorem step124201 : Forces 13 101 11 [1,3,0,0,5,6,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step124202 : Forces 13 101 11 [1,3,10,0,5,6,0,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step287790 : Forces 13 101 13 [1,3,0,10,5,6,0,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step287791 : Forces 13 101 13 [1,3,12,10,5,6,0,0,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step367839 : Forces 13 101 14 [1,3,0,10,5,6,12,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367840 : Forces 13 101 14 [1,3,13,10,5,6,12,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step367841 : Forces 13 101 14 [1,3,0,10,5,6,12,13,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step367842 : Forces 13 101 14 [1,3,0,10,5,6,12,0,8,13,7,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step287792 : Forces 13 101 13 [1,3,0,10,5,6,12,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step367839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367841⟩, True.intro⟩, step367842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367843 : Forces 13 101 14 [1,3,0,10,5,6,0,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367844 : Forces 13 101 14 [1,3,13,10,5,6,0,12,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step413568 : Forces 13 101 15 [1,3,0,10,5,6,13,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413569 : Forces 13 101 15 [1,3,14,10,5,6,13,12,8,0,7,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step413570 : Forces 13 101 15 [1,3,0,10,5,6,13,12,8,14,7,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step367845 : Forces 13 101 14 [1,3,0,10,5,6,13,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step413568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367846 : Forces 13 101 14 [1,3,0,10,5,6,0,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step287793 : Forces 13 101 13 [1,3,0,10,5,6,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step367843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367845⟩, True.intro⟩, True.intro⟩, step367846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287794 : Forces 13 101 13 [1,3,0,10,5,6,0,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step198046 : Forces 13 101 12 [1,3,0,10,5,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step287790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287792⟩, step287793⟩, True.intro⟩, step287794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124203 : Forces 13 101 11 [1,3,0,10,5,6,0,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198046
  decide +kernel

theorem step287795 : Forces 13 101 13 [1,3,0,0,5,6,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step287796 : Forces 13 101 13 [1,3,12,0,5,6,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step367847 : Forces 13 101 14 [1,3,0,12,5,6,10,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367848 : Forces 13 101 14 [1,3,13,12,5,6,10,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step367849 : Forces 13 101 14 [1,3,0,12,5,6,10,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step367850 : Forces 13 101 14 [1,3,0,12,5,6,10,0,8,13,7,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step287797 : Forces 13 101 13 [1,3,0,12,5,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step367847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367849⟩, True.intro⟩, step367850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367851 : Forces 13 101 14 [1,3,0,0,5,6,10,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step367852 : Forces 13 101 14 [1,3,13,0,5,6,10,12,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step413571 : Forces 13 101 15 [1,3,0,13,5,6,10,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413572 : Forces 13 101 15 [1,3,14,13,5,6,10,12,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step413573 : Forces 13 101 15 [1,3,0,13,5,6,10,12,8,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step367853 : Forces 13 101 14 [1,3,0,13,5,6,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step413571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367854 : Forces 13 101 14 [1,3,0,0,5,6,10,12,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step287798 : Forces 13 101 13 [1,3,0,0,5,6,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step367851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367852⟩, step367853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287799 : Forces 13 101 13 [1,3,0,0,5,6,10,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step198047 : Forces 13 101 12 [1,3,0,0,5,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step287795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287796⟩, step287797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287798⟩, True.intro⟩, step287799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124204 : Forces 13 101 11 [1,3,0,0,5,6,10,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198047
  decide +kernel

theorem step287800 : Forces 13 101 13 [1,3,0,0,5,6,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step367855 : Forces 13 101 14 [1,3,12,0,5,6,0,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step367856 : Forces 13 101 14 [1,3,12,13,5,6,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step413574 : Forces 13 101 15 [1,3,12,0,5,6,13,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413575 : Forces 13 101 15 [1,3,12,14,5,6,13,10,8,0,7,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step413576 : Forces 13 101 15 [1,3,12,0,5,6,13,10,8,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step367857 : Forces 13 101 14 [1,3,12,0,5,6,13,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step413574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413577 : Forces 13 101 15 [1,3,12,0,5,6,0,10,8,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413578 : Forces 13 101 15 [1,3,12,14,5,6,0,10,8,13,7,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step413579 : Forces 13 101 15 [1,3,12,0,5,6,14,10,8,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367858 : Forces 13 101 14 [1,3,12,0,5,6,0,10,8,13,7,2] [] Required := by
  refine splitGap ?_ step413577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413578⟩, True.intro⟩, True.intro⟩, step413579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287801 : Forces 13 101 13 [1,3,12,0,5,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step367855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367856⟩, True.intro⟩, True.intro⟩, step367857⟩, True.intro⟩, True.intro⟩, step367858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367859 : Forces 13 101 14 [1,3,0,12,5,6,0,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367860 : Forces 13 101 14 [1,3,13,12,5,6,0,10,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step367861 : Forces 13 101 14 [1,3,0,12,5,6,13,10,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step413580 : Forces 13 101 15 [1,3,0,12,5,6,0,10,8,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413581 : Forces 13 101 15 [1,3,14,12,5,6,0,10,8,13,7,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step413582 : Forces 13 101 15 [1,3,0,12,5,6,14,10,8,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367862 : Forces 13 101 14 [1,3,0,12,5,6,0,10,8,13,7,2] [] Required := by
  refine splitGap ?_ step413580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287802 : Forces 13 101 13 [1,3,0,12,5,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step367859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367861⟩, True.intro⟩, True.intro⟩, step367862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287803 : Forces 13 101 13 [1,3,0,0,5,6,12,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step367863 : Forces 13 101 14 [1,3,0,0,5,6,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step413583 : Forces 13 101 15 [1,3,13,0,5,6,0,10,8,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413584 : Forces 13 101 15 [1,3,13,14,5,6,0,10,8,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413585 : Forces 13 101 15 [1,3,13,0,5,6,14,10,8,12,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step367864 : Forces 13 101 14 [1,3,13,0,5,6,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step413583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413584⟩, True.intro⟩, True.intro⟩, step413585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367865 : Forces 13 101 14 [1,3,0,13,5,6,0,10,8,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step367866 : Forces 13 101 14 [1,3,0,0,5,6,13,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step287804 : Forces 13 101 13 [1,3,0,0,5,6,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step367863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367864⟩, step367865⟩, True.intro⟩, True.intro⟩, step367866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198048 : Forces 13 101 12 [1,3,0,0,5,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step287800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287801⟩, step287802⟩, True.intro⟩, True.intro⟩, step287803⟩, True.intro⟩, True.intro⟩, step287804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124205 : Forces 13 101 11 [1,3,0,0,5,6,0,10,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step198048
  decide +kernel

theorem step287805 : Forces 13 101 13 [1,3,0,0,5,6,0,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step287806 : Forces 13 101 13 [1,3,12,0,5,6,0,0,8,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step287807 : Forces 13 101 13 [1,3,0,12,5,6,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287808 : Forces 13 101 13 [1,3,0,0,5,6,12,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step367867 : Forces 13 101 14 [1,3,0,0,5,6,0,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367868 : Forces 13 101 14 [1,3,13,0,5,6,0,12,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367869 : Forces 13 101 14 [1,3,0,13,5,6,0,12,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step367870 : Forces 13 101 14 [1,3,0,0,5,6,13,12,8,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step287809 : Forces 13 101 13 [1,3,0,0,5,6,0,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step367867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367868⟩, step367869⟩, True.intro⟩, True.intro⟩, step367870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198049 : Forces 13 101 12 [1,3,0,0,5,6,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step287805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287806⟩, step287807⟩, True.intro⟩, True.intro⟩, step287808⟩, step287809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124206 : Forces 13 101 11 [1,3,0,0,5,6,0,0,8,10,7,2] [] Required := by
  refine advance 4 6 ?_ step198049
  decide +kernel

theorem step67953 : Forces 13 101 10 [1,3,0,0,5,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step124201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124202⟩, step124203⟩, True.intro⟩, True.intro⟩, step124204⟩, step124205⟩, True.intro⟩, step124206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31979 : Forces 13 101 9 [1,3,0,0,5,6,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67953
  decide +kernel

theorem step124207 : Forces 13 101 11 [1,3,0,0,5,6,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step124208 : Forces 13 101 11 [1,3,10,0,5,6,0,0,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73982908)] ?_
  decide +kernel

theorem step124209 : Forces 13 101 11 [1,3,0,10,5,6,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step124210 : Forces 13 101 11 [1,3,0,0,5,6,10,0,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step287810 : Forces 13 101 13 [1,3,0,0,5,6,0,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step287811 : Forces 13 101 13 [1,3,12,0,5,6,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287812 : Forces 13 101 13 [1,3,0,12,5,6,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step367871 : Forces 13 101 14 [1,3,0,0,5,6,12,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step367872 : Forces 13 101 14 [1,3,13,0,5,6,12,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367873 : Forces 13 101 14 [1,3,0,13,5,6,12,10,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step367874 : Forces 13 101 14 [1,3,0,0,5,6,12,10,13,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step287813 : Forces 13 101 13 [1,3,0,0,5,6,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step367871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367872⟩, step367873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367875 : Forces 13 101 14 [1,3,0,0,5,6,0,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367876 : Forces 13 101 14 [1,3,13,0,5,6,0,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413586 : Forces 13 101 15 [1,3,0,13,5,6,0,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413587 : Forces 13 101 15 [1,3,14,13,5,6,0,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413588 : Forces 13 101 15 [1,3,0,13,5,6,14,10,12,8,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step367877 : Forces 13 101 14 [1,3,0,13,5,6,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step413586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367878 : Forces 13 101 14 [1,3,0,0,5,6,13,10,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step287814 : Forces 13 101 13 [1,3,0,0,5,6,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step367875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367876⟩, step367877⟩, True.intro⟩, True.intro⟩, step367878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198050 : Forces 13 101 12 [1,3,0,0,5,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step287810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287811⟩, step287812⟩, True.intro⟩, True.intro⟩, step287813⟩, True.intro⟩, step287814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124211 : Forces 13 101 11 [1,3,0,0,5,6,0,10,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step198050
  decide +kernel

theorem step287815 : Forces 13 101 13 [1,3,0,0,5,6,0,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step287816 : Forces 13 101 13 [1,3,12,0,5,6,0,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287817 : Forces 13 101 13 [1,3,0,12,5,6,0,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287818 : Forces 13 101 13 [1,3,0,0,5,6,12,0,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step367879 : Forces 13 101 14 [1,3,0,0,5,6,0,12,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367880 : Forces 13 101 14 [1,3,13,0,5,6,0,12,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367881 : Forces 13 101 14 [1,3,0,13,5,6,0,12,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step367882 : Forces 13 101 14 [1,3,0,0,5,6,13,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step287819 : Forces 13 101 13 [1,3,0,0,5,6,0,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step367879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367880⟩, step367881⟩, True.intro⟩, True.intro⟩, step367882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198051 : Forces 13 101 12 [1,3,0,0,5,6,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step287815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287816⟩, step287817⟩, True.intro⟩, True.intro⟩, step287818⟩, step287819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124212 : Forces 13 101 11 [1,3,0,0,5,6,0,0,10,8,7,2] [] Required := by
  refine advance 4 6 ?_ step198051
  decide +kernel

theorem step67954 : Forces 13 101 10 [1,3,0,0,5,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step124207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124208⟩, step124209⟩, True.intro⟩, True.intro⟩, step124210⟩, step124211⟩, step124212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31980 : Forces 13 101 9 [1,3,0,0,5,6,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67954
  decide +kernel

theorem step14402 : Forces 13 101 8 [1,3,0,0,5,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step31974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31975⟩, step31976⟩, True.intro⟩, True.intro⟩, step31977⟩, step31978⟩, step31979⟩, step31980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14403 : Forces 13 101 8 [1,3,0,0,5,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
