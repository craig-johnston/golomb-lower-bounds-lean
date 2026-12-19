import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24629 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step24630 : Forces 13 101 9 [1,2,8,7,0,0,0,6,0,0,5,4] [] Required := by
  refine priced 9999 [(251,p 0x32c9894154d118a40c51862882942),(171,p 0x32c9894134d118a40c51862882942),(251,p 0x32c94941344f14a40a51852882942),(164,p 0x196494a09a278a520528c2944),(178,p 0x65525282689e2948),(105,p 0x65525282289a2948),(171,p 0x195494a08a2314a),(181,p 0x195494a089e314a),(101,p 0x194c94a089e314a),(4,p 0x6494a489e314a),(177,p 0x5c94a489e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

theorem step106707 : Forces 13 101 11 [1,2,0,7,8,0,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106708 : Forces 13 101 11 [1,2,10,7,8,0,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step172879 : Forces 13 101 12 [1,2,0,7,8,10,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172880 : Forces 13 101 12 [1,2,11,7,8,10,0,6,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step260860 : Forces 13 101 13 [1,2,0,7,8,10,11,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260861 : Forces 13 101 13 [1,2,12,7,8,10,11,6,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step260862 : Forces 13 101 13 [1,2,0,7,8,10,11,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260863 : Forces 13 101 13 [1,2,0,7,8,10,11,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step172881 : Forces 13 101 12 [1,2,0,7,8,10,11,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step260860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260862⟩, step260863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260864 : Forces 13 101 13 [1,2,0,7,8,10,0,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260865 : Forces 13 101 13 [1,2,12,7,8,10,0,6,11,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step260866 : Forces 13 101 13 [1,2,0,7,8,10,12,6,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260867 : Forces 13 101 13 [1,2,0,7,8,10,0,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172882 : Forces 13 101 12 [1,2,0,7,8,10,0,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step260864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260866⟩, True.intro⟩, True.intro⟩, step260867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260868 : Forces 13 101 13 [1,2,0,7,8,10,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260869 : Forces 13 101 13 [1,2,12,7,8,10,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step260870 : Forces 13 101 13 [1,2,0,7,8,10,12,6,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260871 : Forces 13 101 13 [1,2,0,7,8,10,0,6,12,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172883 : Forces 13 101 12 [1,2,0,7,8,10,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step260868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260870⟩, True.intro⟩, step260871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106709 : Forces 13 101 11 [1,2,0,7,8,10,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172881⟩, True.intro⟩, step172882⟩, step172883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172884 : Forces 13 101 12 [1,2,0,7,8,0,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172885 : Forces 13 101 12 [1,2,11,7,8,0,10,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step260872 : Forces 13 101 13 [1,2,0,7,8,11,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260873 : Forces 13 101 13 [1,2,12,7,8,11,10,6,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step352312 : Forces 13 101 14 [1,2,0,7,8,11,10,6,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352313 : Forces 13 101 14 [1,2,13,7,8,11,10,6,12,0,5,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step352314 : Forces 13 101 14 [1,2,0,7,8,11,10,6,12,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step260874 : Forces 13 101 13 [1,2,0,7,8,11,10,6,12,0,5,4] [] Required := by
  refine splitGap ?_ step352312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260875 : Forces 13 101 13 [1,2,0,7,8,11,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step172886 : Forces 13 101 12 [1,2,0,7,8,11,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step260872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260874⟩, step260875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260876 : Forces 13 101 13 [1,2,0,7,8,0,10,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260877 : Forces 13 101 13 [1,2,12,7,8,0,10,6,11,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step260878 : Forces 13 101 13 [1,2,0,7,8,12,10,6,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260879 : Forces 13 101 13 [1,2,0,7,8,0,10,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172887 : Forces 13 101 12 [1,2,0,7,8,0,10,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step260876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260877⟩, True.intro⟩, True.intro⟩, step260878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172888 : Forces 13 101 12 [1,2,0,7,8,0,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106710 : Forces 13 101 11 [1,2,0,7,8,0,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172885⟩, True.intro⟩, True.intro⟩, step172886⟩, True.intro⟩, True.intro⟩, step172887⟩, step172888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172889 : Forces 13 101 12 [1,2,0,7,8,0,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step172890 : Forces 13 101 12 [1,2,11,7,8,0,0,6,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step260880 : Forces 13 101 13 [1,2,0,7,8,11,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260881 : Forces 13 101 13 [1,2,12,7,8,11,0,6,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step352315 : Forces 13 101 14 [1,2,0,7,8,11,12,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352316 : Forces 13 101 14 [1,2,13,7,8,11,12,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352317 : Forces 13 101 14 [1,2,0,7,8,11,12,6,10,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step260882 : Forces 13 101 13 [1,2,0,7,8,11,12,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step352315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352318 : Forces 13 101 14 [1,2,0,7,8,11,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352319 : Forces 13 101 14 [1,2,13,7,8,11,0,6,10,12,5,4] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step352320 : Forces 13 101 14 [1,2,0,7,8,11,13,6,10,12,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step260883 : Forces 13 101 13 [1,2,0,7,8,11,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step352318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172891 : Forces 13 101 12 [1,2,0,7,8,11,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260882⟩, True.intro⟩, True.intro⟩, step260883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260884 : Forces 13 101 13 [1,2,0,7,8,0,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260885 : Forces 13 101 13 [1,2,12,7,8,0,11,6,10,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step260886 : Forces 13 101 13 [1,2,0,7,8,12,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260887 : Forces 13 101 13 [1,2,0,7,8,0,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172892 : Forces 13 101 12 [1,2,0,7,8,0,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260885⟩, True.intro⟩, True.intro⟩, step260886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172893 : Forces 13 101 12 [1,2,0,7,8,0,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106711 : Forces 13 101 11 [1,2,0,7,8,0,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step172889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172890⟩, True.intro⟩, True.intro⟩, step172891⟩, step172892⟩, True.intro⟩, True.intro⟩, step172893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106712 : Forces 13 101 11 [1,2,0,7,8,0,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step55035 : Forces 13 101 10 [1,2,0,7,8,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106708⟩, True.intro⟩, True.intro⟩, step106709⟩, step106710⟩, True.intro⟩, step106711⟩, step106712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24631 : Forces 13 101 9 [1,2,0,7,8,0,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55035
  decide +kernel

theorem step106713 : Forces 13 101 11 [1,2,0,7,0,8,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106714 : Forces 13 101 11 [1,2,10,7,0,8,0,6,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step172894 : Forces 13 101 12 [1,2,0,7,10,8,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172895 : Forces 13 101 12 [1,2,11,7,10,8,0,6,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step172896 : Forces 13 101 12 [1,2,0,7,10,8,11,6,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step172897 : Forces 13 101 12 [1,2,0,7,10,8,0,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step260888 : Forces 13 101 13 [1,2,0,7,10,8,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260889 : Forces 13 101 13 [1,2,12,7,10,8,0,6,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step260890 : Forces 13 101 13 [1,2,0,7,10,8,12,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step260891 : Forces 13 101 13 [1,2,0,7,10,8,0,6,12,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172898 : Forces 13 101 12 [1,2,0,7,10,8,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step260888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260890⟩, True.intro⟩, step260891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106715 : Forces 13 101 11 [1,2,0,7,10,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172896⟩, True.intro⟩, step172897⟩, step172898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172899 : Forces 13 101 12 [1,2,0,7,0,8,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172900 : Forces 13 101 12 [1,2,11,7,0,8,10,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step172901 : Forces 13 101 12 [1,2,0,7,11,8,10,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step260892 : Forces 13 101 13 [1,2,0,7,0,8,10,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260893 : Forces 13 101 13 [1,2,12,7,0,8,10,6,11,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step260894 : Forces 13 101 13 [1,2,0,7,12,8,10,6,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260895 : Forces 13 101 13 [1,2,0,7,0,8,10,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172902 : Forces 13 101 12 [1,2,0,7,0,8,10,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step260892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260893⟩, True.intro⟩, step260894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172903 : Forces 13 101 12 [1,2,0,7,0,8,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106716 : Forces 13 101 11 [1,2,0,7,0,8,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172900⟩, True.intro⟩, step172901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172902⟩, step172903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172904 : Forces 13 101 12 [1,2,0,7,0,8,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172905 : Forces 13 101 12 [1,2,11,7,0,8,0,6,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step260896 : Forces 13 101 13 [1,2,0,7,11,8,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260897 : Forces 13 101 13 [1,2,12,7,11,8,0,6,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step260898 : Forces 13 101 13 [1,2,0,7,11,8,12,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step352321 : Forces 13 101 14 [1,2,0,7,11,8,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352322 : Forces 13 101 14 [1,2,13,7,11,8,0,6,10,12,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step352323 : Forces 13 101 14 [1,2,0,7,11,8,13,6,10,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step260899 : Forces 13 101 13 [1,2,0,7,11,8,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step352321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172906 : Forces 13 101 12 [1,2,0,7,11,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260898⟩, True.intro⟩, True.intro⟩, step260899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260900 : Forces 13 101 13 [1,2,0,7,0,8,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260901 : Forces 13 101 13 [1,2,12,7,0,8,11,6,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step260902 : Forces 13 101 13 [1,2,0,7,12,8,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260903 : Forces 13 101 13 [1,2,0,7,0,8,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172907 : Forces 13 101 12 [1,2,0,7,0,8,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260901⟩, True.intro⟩, step260902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172908 : Forces 13 101 12 [1,2,0,7,0,8,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106717 : Forces 13 101 11 [1,2,0,7,0,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step172904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172905⟩, True.intro⟩, step172906⟩, True.intro⟩, step172907⟩, True.intro⟩, True.intro⟩, step172908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172909 : Forces 13 101 12 [1,2,0,7,0,8,0,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172910 : Forces 13 101 12 [1,2,11,7,0,8,0,6,0,10,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step172911 : Forces 13 101 12 [1,2,0,7,11,8,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step172912 : Forces 13 101 12 [1,2,0,7,0,8,11,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step260904 : Forces 13 101 13 [1,2,0,7,0,8,0,6,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260905 : Forces 13 101 13 [1,2,12,7,0,8,0,6,11,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step260906 : Forces 13 101 13 [1,2,0,7,12,8,0,6,11,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step260907 : Forces 13 101 13 [1,2,0,7,0,8,12,6,11,10,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step172913 : Forces 13 101 12 [1,2,0,7,0,8,0,6,11,10,5,4] [] Required := by
  refine splitGap ?_ step260904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260905⟩, True.intro⟩, step260906⟩, True.intro⟩, step260907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106718 : Forces 13 101 11 [1,2,0,7,0,8,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step172909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172910⟩, True.intro⟩, step172911⟩, True.intro⟩, step172912⟩, True.intro⟩, step172913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55036 : Forces 13 101 10 [1,2,0,7,0,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106714⟩, True.intro⟩, step106715⟩, True.intro⟩, step106716⟩, True.intro⟩, step106717⟩, step106718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24632 : Forces 13 101 9 [1,2,0,7,0,8,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55036
  decide +kernel

theorem step106719 : Forces 13 101 11 [1,2,0,7,0,0,8,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106720 : Forces 13 101 11 [1,2,10,7,0,0,8,6,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step172914 : Forces 13 101 12 [1,2,0,7,10,0,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172915 : Forces 13 101 12 [1,2,11,7,10,0,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260908 : Forces 13 101 13 [1,2,0,7,10,11,8,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260909 : Forces 13 101 13 [1,2,12,7,10,11,8,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352324 : Forces 13 101 14 [1,2,0,7,10,11,8,6,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352325 : Forces 13 101 14 [1,2,13,7,10,11,8,6,12,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step352326 : Forces 13 101 14 [1,2,0,7,10,11,8,6,12,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step260910 : Forces 13 101 13 [1,2,0,7,10,11,8,6,12,0,5,4] [] Required := by
  refine splitGap ?_ step352324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260911 : Forces 13 101 13 [1,2,0,7,10,11,8,6,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172916 : Forces 13 101 12 [1,2,0,7,10,11,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step260908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260910⟩, step260911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172917 : Forces 13 101 12 [1,2,0,7,10,0,8,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step260912 : Forces 13 101 13 [1,2,0,7,10,0,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260913 : Forces 13 101 13 [1,2,12,7,10,0,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step260914 : Forces 13 101 13 [1,2,0,7,10,12,8,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step260915 : Forces 13 101 13 [1,2,0,7,10,0,8,6,12,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172918 : Forces 13 101 12 [1,2,0,7,10,0,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step260912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260913⟩, True.intro⟩, True.intro⟩, step260914⟩, True.intro⟩, True.intro⟩, step260915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106721 : Forces 13 101 11 [1,2,0,7,10,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172915⟩, True.intro⟩, True.intro⟩, step172916⟩, True.intro⟩, True.intro⟩, step172917⟩, step172918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172919 : Forces 13 101 12 [1,2,0,7,0,10,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172920 : Forces 13 101 12 [1,2,11,7,0,10,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172921 : Forces 13 101 12 [1,2,0,7,11,10,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step260916 : Forces 13 101 13 [1,2,0,7,0,10,8,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260917 : Forces 13 101 13 [1,2,12,7,0,10,8,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352327 : Forces 13 101 14 [1,2,0,7,12,10,8,6,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352328 : Forces 13 101 14 [1,2,13,7,12,10,8,6,11,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step352329 : Forces 13 101 14 [1,2,0,7,12,10,8,6,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step260918 : Forces 13 101 13 [1,2,0,7,12,10,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step352327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260919 : Forces 13 101 13 [1,2,0,7,0,10,8,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172922 : Forces 13 101 12 [1,2,0,7,0,10,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step260916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260917⟩, True.intro⟩, step260918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260920 : Forces 13 101 13 [1,2,0,7,0,10,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260921 : Forces 13 101 13 [1,2,12,7,0,10,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352330 : Forces 13 101 14 [1,2,0,7,12,10,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352331 : Forces 13 101 14 [1,2,13,7,12,10,8,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step352332 : Forces 13 101 14 [1,2,0,7,12,10,8,6,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step260922 : Forces 13 101 13 [1,2,0,7,12,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step352330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260923 : Forces 13 101 13 [1,2,0,7,0,10,8,6,12,11,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step172923 : Forces 13 101 12 [1,2,0,7,0,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step260920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260921⟩, True.intro⟩, step260922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106722 : Forces 13 101 11 [1,2,0,7,0,10,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172920⟩, True.intro⟩, step172921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172922⟩, step172923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172924 : Forces 13 101 12 [1,2,0,7,0,0,8,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172925 : Forces 13 101 12 [1,2,11,7,0,0,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260924 : Forces 13 101 13 [1,2,0,7,11,0,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260925 : Forces 13 101 13 [1,2,12,7,11,0,8,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352333 : Forces 13 101 14 [1,2,0,7,11,12,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352334 : Forces 13 101 14 [1,2,13,7,11,12,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352335 : Forces 13 101 14 [1,2,0,7,11,12,8,6,10,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step260926 : Forces 13 101 13 [1,2,0,7,11,12,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step352333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260927 : Forces 13 101 13 [1,2,0,7,11,0,8,6,10,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172926 : Forces 13 101 12 [1,2,0,7,11,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260925⟩, True.intro⟩, True.intro⟩, step260926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260928 : Forces 13 101 13 [1,2,0,7,0,11,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260929 : Forces 13 101 13 [1,2,12,7,0,11,8,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step260930 : Forces 13 101 13 [1,2,0,7,12,11,8,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step260931 : Forces 13 101 13 [1,2,0,7,0,11,8,6,10,12,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step172927 : Forces 13 101 12 [1,2,0,7,0,11,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260929⟩, True.intro⟩, step260930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172928 : Forces 13 101 12 [1,2,0,7,0,0,8,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106723 : Forces 13 101 11 [1,2,0,7,0,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step172924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172925⟩, True.intro⟩, step172926⟩, step172927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172929 : Forces 13 101 12 [1,2,0,7,0,0,8,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step172930 : Forces 13 101 12 [1,2,11,7,0,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260932 : Forces 13 101 13 [1,2,0,7,11,0,8,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260933 : Forces 13 101 13 [1,2,12,7,11,0,8,6,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step352336 : Forces 13 101 14 [1,2,0,7,11,12,8,6,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352337 : Forces 13 101 14 [1,2,13,7,11,12,8,6,0,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step352338 : Forces 13 101 14 [1,2,0,7,11,12,8,6,13,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step260934 : Forces 13 101 13 [1,2,0,7,11,12,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step352336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260935 : Forces 13 101 13 [1,2,0,7,11,0,8,6,12,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172931 : Forces 13 101 12 [1,2,0,7,11,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step260932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260933⟩, True.intro⟩, True.intro⟩, step260934⟩, True.intro⟩, True.intro⟩, step260935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172932 : Forces 13 101 12 [1,2,0,7,0,11,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step172933 : Forces 13 101 12 [1,2,0,7,0,0,8,6,11,10,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106724 : Forces 13 101 11 [1,2,0,7,0,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step172929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172930⟩, True.intro⟩, step172931⟩, step172932⟩, True.intro⟩, True.intro⟩, step172933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55037 : Forces 13 101 10 [1,2,0,7,0,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106720⟩, True.intro⟩, step106721⟩, step106722⟩, True.intro⟩, True.intro⟩, step106723⟩, step106724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24633 : Forces 13 101 9 [1,2,0,7,0,0,8,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55037
  decide +kernel

theorem step106725 : Forces 13 101 11 [1,2,0,7,0,0,0,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step106726 : Forces 13 101 11 [1,2,10,7,0,0,0,6,8,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step172934 : Forces 13 101 12 [1,2,0,7,10,0,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step172935 : Forces 13 101 12 [1,2,11,7,10,0,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step260936 : Forces 13 101 13 [1,2,0,7,10,11,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260937 : Forces 13 101 13 [1,2,12,7,10,11,0,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352339 : Forces 13 101 14 [1,2,0,7,10,11,12,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352340 : Forces 13 101 14 [1,2,13,7,10,11,12,6,8,0,5,4] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step352341 : Forces 13 101 14 [1,2,0,7,10,11,12,6,8,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step260938 : Forces 13 101 13 [1,2,0,7,10,11,12,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260939 : Forces 13 101 13 [1,2,0,7,10,11,0,6,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172936 : Forces 13 101 12 [1,2,0,7,10,11,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step260936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260938⟩, True.intro⟩, True.intro⟩, step260939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172937 : Forces 13 101 12 [1,2,0,7,10,0,11,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step172938 : Forces 13 101 12 [1,2,0,7,10,0,0,6,8,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step106727 : Forces 13 101 11 [1,2,0,7,10,0,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step172934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172935⟩, True.intro⟩, True.intro⟩, step172936⟩, step172937⟩, True.intro⟩, True.intro⟩, step172938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172939 : Forces 13 101 12 [1,2,0,7,0,10,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172940 : Forces 13 101 12 [1,2,11,7,0,10,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step260940 : Forces 13 101 13 [1,2,0,7,11,10,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260941 : Forces 13 101 13 [1,2,12,7,11,10,0,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step260942 : Forces 13 101 13 [1,2,0,7,11,10,12,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260943 : Forces 13 101 13 [1,2,0,7,11,10,0,6,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172941 : Forces 13 101 12 [1,2,0,7,11,10,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step260940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260942⟩, True.intro⟩, True.intro⟩, step260943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260944 : Forces 13 101 13 [1,2,0,7,0,10,11,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260945 : Forces 13 101 13 [1,2,12,7,0,10,11,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352342 : Forces 13 101 14 [1,2,0,7,12,10,11,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352343 : Forces 13 101 14 [1,2,13,7,12,10,11,6,8,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step352344 : Forces 13 101 14 [1,2,0,7,12,10,11,6,8,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step260946 : Forces 13 101 13 [1,2,0,7,12,10,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260947 : Forces 13 101 13 [1,2,0,7,0,10,11,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step172942 : Forces 13 101 12 [1,2,0,7,0,10,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step260944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260945⟩, True.intro⟩, step260946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172943 : Forces 13 101 12 [1,2,0,7,0,10,0,6,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106728 : Forces 13 101 11 [1,2,0,7,0,10,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step172939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172940⟩, True.intro⟩, step172941⟩, True.intro⟩, step172942⟩, True.intro⟩, True.intro⟩, step172943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172944 : Forces 13 101 12 [1,2,0,7,0,0,10,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172945 : Forces 13 101 12 [1,2,11,7,0,0,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step260948 : Forces 13 101 13 [1,2,0,7,11,0,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260949 : Forces 13 101 13 [1,2,12,7,11,0,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352345 : Forces 13 101 14 [1,2,0,7,11,12,10,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352346 : Forces 13 101 14 [1,2,13,7,11,12,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352347 : Forces 13 101 14 [1,2,0,7,11,12,10,6,8,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step260950 : Forces 13 101 13 [1,2,0,7,11,12,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260951 : Forces 13 101 13 [1,2,0,7,11,0,10,6,8,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step172946 : Forces 13 101 12 [1,2,0,7,11,0,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step260948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260949⟩, True.intro⟩, True.intro⟩, step260950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260952 : Forces 13 101 13 [1,2,0,7,0,11,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260953 : Forces 13 101 13 [1,2,12,7,0,11,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352348 : Forces 13 101 14 [1,2,0,7,12,11,10,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352349 : Forces 13 101 14 [1,2,13,7,12,11,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352350 : Forces 13 101 14 [1,2,0,7,12,11,10,6,8,13,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step260954 : Forces 13 101 13 [1,2,0,7,12,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260955 : Forces 13 101 13 [1,2,0,7,0,11,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step172947 : Forces 13 101 12 [1,2,0,7,0,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step260952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260953⟩, True.intro⟩, step260954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172948 : Forces 13 101 12 [1,2,0,7,0,0,10,6,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106729 : Forces 13 101 11 [1,2,0,7,0,0,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step172944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172945⟩, True.intro⟩, step172946⟩, step172947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106730 : Forces 13 101 11 [1,2,0,7,0,0,0,6,8,10,5,4] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step55038 : Forces 13 101 10 [1,2,0,7,0,0,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step106725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106726⟩, True.intro⟩, step106727⟩, step106728⟩, step106729⟩, True.intro⟩, True.intro⟩, step106730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24634 : Forces 13 101 9 [1,2,0,7,0,0,0,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55038
  decide +kernel

theorem step106731 : Forces 13 101 11 [1,2,0,7,0,0,0,6,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step106732 : Forces 13 101 11 [1,2,10,7,0,0,0,6,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step106733 : Forces 13 101 11 [1,2,0,7,10,0,0,6,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step172949 : Forces 13 101 12 [1,2,0,7,0,10,0,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172950 : Forces 13 101 12 [1,2,11,7,0,10,0,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step260956 : Forces 13 101 13 [1,2,0,7,11,10,0,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260957 : Forces 13 101 13 [1,2,12,7,11,10,0,6,0,8,5,4] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step260958 : Forces 13 101 13 [1,2,0,7,11,10,12,6,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260959 : Forces 13 101 13 [1,2,0,7,11,10,0,6,12,8,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172951 : Forces 13 101 12 [1,2,0,7,11,10,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step260956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260958⟩, True.intro⟩, step260959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172952 : Forces 13 101 12 [1,2,0,7,0,10,11,6,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step172953 : Forces 13 101 12 [1,2,0,7,0,10,0,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step106734 : Forces 13 101 11 [1,2,0,7,0,10,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step172949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172950⟩, True.intro⟩, step172951⟩, True.intro⟩, step172952⟩, True.intro⟩, step172953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172954 : Forces 13 101 12 [1,2,0,7,0,0,10,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step172955 : Forces 13 101 12 [1,2,11,7,0,0,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step260960 : Forces 13 101 13 [1,2,0,7,11,0,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step260961 : Forces 13 101 13 [1,2,12,7,11,0,10,6,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step405478 : Forces 13 101 15 [1,2,0,7,11,12,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405479 : Forces 13 101 15 [1,2,14,7,11,12,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405480 : Forces 13 101 15 [1,2,0,7,11,12,10,6,14,8,5,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step352351 : Forces 13 101 14 [1,2,0,7,11,12,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step405478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260962 : Forces 13 101 13 [1,2,0,7,11,12,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352351
  decide +kernel

theorem step260963 : Forces 13 101 13 [1,2,0,7,11,0,10,6,12,8,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172956 : Forces 13 101 12 [1,2,0,7,11,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step260960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260961⟩, True.intro⟩, True.intro⟩, step260962⟩, True.intro⟩, True.intro⟩, step260963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260964 : Forces 13 101 13 [1,2,0,7,0,11,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step260965 : Forces 13 101 13 [1,2,12,7,0,11,10,6,0,8,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step405481 : Forces 13 101 15 [1,2,0,7,12,11,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405482 : Forces 13 101 15 [1,2,14,7,12,11,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405483 : Forces 13 101 15 [1,2,0,7,12,11,10,6,14,8,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step352352 : Forces 13 101 14 [1,2,0,7,12,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step405481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260966 : Forces 13 101 13 [1,2,0,7,12,11,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352352
  decide +kernel

theorem step260967 : Forces 13 101 13 [1,2,0,7,0,11,10,6,12,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step172957 : Forces 13 101 12 [1,2,0,7,0,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step260964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260965⟩, True.intro⟩, step260966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172958 : Forces 13 101 12 [1,2,0,7,0,0,10,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step106735 : Forces 13 101 11 [1,2,0,7,0,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step172954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172955⟩, True.intro⟩, step172956⟩, step172957⟩, True.intro⟩, True.intro⟩, step172958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106736 : Forces 13 101 11 [1,2,0,7,0,0,0,6,10,8,5,4] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step55039 : Forces 13 101 10 [1,2,0,7,0,0,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step106731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106732⟩, True.intro⟩, step106733⟩, step106734⟩, step106735⟩, True.intro⟩, step106736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24635 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55039
  decide +kernel

theorem step11071 : Forces 13 101 8 [1,2,0,7,0,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step24629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24630⟩, True.intro⟩, step24631⟩, step24632⟩, step24633⟩, True.intro⟩, step24634⟩, step24635⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
