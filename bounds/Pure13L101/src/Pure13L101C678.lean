import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119928 : Forces 13 101 11 [1,7,0,9,4,0,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step119929 : Forces 13 101 11 [1,7,10,9,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6592d282689062873103186),(1,p 0x32c9694134483143188)] ?_
  decide +kernel

theorem step190871 : Forces 13 101 12 [1,7,0,9,4,10,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190872 : Forces 13 101 12 [1,7,11,9,4,10,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278774 : Forces 13 101 13 [1,7,0,9,4,10,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278775 : Forces 13 101 13 [1,7,12,9,4,10,11,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step278776 : Forces 13 101 13 [1,7,0,9,4,10,11,6,12,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278777 : Forces 13 101 13 [1,7,0,9,4,10,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190873 : Forces 13 101 12 [1,7,0,9,4,10,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278776⟩, step278777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278778 : Forces 13 101 13 [1,7,0,9,4,10,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278779 : Forces 13 101 13 [1,7,12,9,4,10,0,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278780 : Forces 13 101 13 [1,7,0,9,4,10,12,6,11,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278781 : Forces 13 101 13 [1,7,0,9,4,10,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190874 : Forces 13 101 12 [1,7,0,9,4,10,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278780⟩, True.intro⟩, True.intro⟩, step278781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190875 : Forces 13 101 12 [1,7,0,9,4,10,0,6,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119930 : Forces 13 101 11 [1,7,0,9,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190873⟩, True.intro⟩, step190874⟩, step190875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190876 : Forces 13 101 12 [1,7,0,9,4,0,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190877 : Forces 13 101 12 [1,7,11,9,4,0,10,6,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32c98940949c89062873103186)] ?_
  decide +kernel

theorem step278782 : Forces 13 101 13 [1,7,0,9,4,11,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278783 : Forces 13 101 13 [1,7,12,9,4,11,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step278784 : Forces 13 101 13 [1,7,0,9,4,11,10,6,12,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278785 : Forces 13 101 13 [1,7,0,9,4,11,10,6,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step190878 : Forces 13 101 12 [1,7,0,9,4,11,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278784⟩, step278785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278786 : Forces 13 101 13 [1,7,0,9,4,0,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step411112 : Forces 13 101 15 [1,7,12,9,4,0,10,6,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step411113 : Forces 13 101 15 [1,7,12,9,4,14,10,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411114 : Forces 13 101 15 [1,7,12,9,4,0,10,6,11,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step362980 : Forces 13 101 14 [1,7,12,9,4,0,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step411112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278787 : Forces 13 101 13 [1,7,12,9,4,0,10,6,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362980
  decide +kernel

theorem step278788 : Forces 13 101 13 [1,7,0,9,4,12,10,6,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step278789 : Forces 13 101 13 [1,7,0,9,4,0,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190879 : Forces 13 101 12 [1,7,0,9,4,0,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278787⟩, True.intro⟩, True.intro⟩, step278788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190880 : Forces 13 101 12 [1,7,0,9,4,0,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119931 : Forces 13 101 11 [1,7,0,9,4,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190877⟩, True.intro⟩, True.intro⟩, step190878⟩, True.intro⟩, True.intro⟩, step190879⟩, step190880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190881 : Forces 13 101 12 [1,7,0,9,4,0,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190882 : Forces 13 101 12 [1,7,11,9,4,0,0,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step278790 : Forces 13 101 13 [1,7,0,9,4,11,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278791 : Forces 13 101 13 [1,7,12,9,4,11,0,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278792 : Forces 13 101 13 [1,7,0,9,4,11,12,6,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278793 : Forces 13 101 13 [1,7,0,9,4,11,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step190883 : Forces 13 101 12 [1,7,0,9,4,11,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278792⟩, True.intro⟩, True.intro⟩, step278793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278794 : Forces 13 101 13 [1,7,0,9,4,0,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278795 : Forces 13 101 13 [1,7,12,9,4,0,11,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52089062873103186)] ?_
  decide +kernel

theorem step278796 : Forces 13 101 13 [1,7,0,9,4,12,11,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step278797 : Forces 13 101 13 [1,7,0,9,4,0,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190884 : Forces 13 101 12 [1,7,0,9,4,0,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278795⟩, True.intro⟩, True.intro⟩, step278796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190885 : Forces 13 101 12 [1,7,0,9,4,0,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119932 : Forces 13 101 11 [1,7,0,9,4,0,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step190881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190882⟩, True.intro⟩, True.intro⟩, step190883⟩, step190884⟩, True.intro⟩, True.intro⟩, step190885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190886 : Forces 13 101 12 [1,7,0,9,4,0,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step190887 : Forces 13 101 12 [1,7,11,9,4,0,0,6,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1931282689062873103186)] ?_
  decide +kernel

theorem step190888 : Forces 13 101 12 [1,7,0,9,4,11,0,6,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step190889 : Forces 13 101 12 [1,7,0,9,4,0,11,6,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step190890 : Forces 13 101 12 [1,7,0,9,4,0,0,6,11,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step119933 : Forces 13 101 11 [1,7,0,9,4,0,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step190886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190887⟩, True.intro⟩, True.intro⟩, step190888⟩, step190889⟩, True.intro⟩, step190890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65202 : Forces 13 101 10 [1,7,0,9,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119929⟩, True.intro⟩, True.intro⟩, step119930⟩, step119931⟩, True.intro⟩, step119932⟩, step119933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119934 : Forces 13 101 11 [1,7,0,0,4,9,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step190891 : Forces 13 101 12 [1,7,10,0,4,9,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190892 : Forces 13 101 12 [1,7,10,11,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step190893 : Forces 13 101 12 [1,7,10,0,4,9,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step190894 : Forces 13 101 12 [1,7,10,0,4,9,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step190895 : Forces 13 101 12 [1,7,10,0,4,9,0,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119935 : Forces 13 101 11 [1,7,10,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190892⟩, True.intro⟩, True.intro⟩, step190893⟩, True.intro⟩, step190894⟩, step190895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190896 : Forces 13 101 12 [1,7,0,10,4,9,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190897 : Forces 13 101 12 [1,7,11,10,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278798 : Forces 13 101 13 [1,7,0,10,4,9,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278799 : Forces 13 101 13 [1,7,12,10,4,9,11,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step278800 : Forces 13 101 13 [1,7,0,10,4,9,11,6,12,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278801 : Forces 13 101 13 [1,7,0,10,4,9,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190898 : Forces 13 101 12 [1,7,0,10,4,9,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278800⟩, step278801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278802 : Forces 13 101 13 [1,7,0,10,4,9,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278803 : Forces 13 101 13 [1,7,12,10,4,9,0,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278804 : Forces 13 101 13 [1,7,0,10,4,9,12,6,11,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278805 : Forces 13 101 13 [1,7,0,10,4,9,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190899 : Forces 13 101 12 [1,7,0,10,4,9,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278804⟩, True.intro⟩, True.intro⟩, step278805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190900 : Forces 13 101 12 [1,7,0,10,4,9,0,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119936 : Forces 13 101 11 [1,7,0,10,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190898⟩, True.intro⟩, step190899⟩, step190900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190901 : Forces 13 101 12 [1,7,0,0,4,9,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190902 : Forces 13 101 12 [1,7,11,0,4,9,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step278806 : Forces 13 101 13 [1,7,0,11,4,9,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278807 : Forces 13 101 13 [1,7,12,11,4,9,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step278808 : Forces 13 101 13 [1,7,0,11,4,9,10,6,12,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278809 : Forces 13 101 13 [1,7,0,11,4,9,10,6,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step190903 : Forces 13 101 12 [1,7,0,11,4,9,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278808⟩, step278809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278810 : Forces 13 101 13 [1,7,0,0,4,9,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278811 : Forces 13 101 13 [1,7,12,0,4,9,10,6,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step278812 : Forces 13 101 13 [1,7,0,12,4,9,10,6,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278813 : Forces 13 101 13 [1,7,0,0,4,9,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190904 : Forces 13 101 12 [1,7,0,0,4,9,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278811⟩, step278812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190905 : Forces 13 101 12 [1,7,0,0,4,9,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119937 : Forces 13 101 11 [1,7,0,0,4,9,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190902⟩, step190903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190904⟩, step190905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190906 : Forces 13 101 12 [1,7,0,0,4,9,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step278814 : Forces 13 101 13 [1,7,11,0,4,9,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278815 : Forces 13 101 13 [1,7,11,12,4,9,0,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step278816 : Forces 13 101 13 [1,7,11,0,4,9,12,6,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step435385 : Forces 13 101 16 [1,7,11,0,4,9,0,6,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step435386 : Forces 13 101 16 [1,7,11,15,4,9,0,6,10,12,2,3] [] Required := by
  refine collision 1 4 7 12 33 ?_
  decide +kernel

theorem step435387 : Forces 13 101 16 [1,7,11,0,4,9,15,6,10,12,2,3] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step411115 : Forces 13 101 15 [1,7,11,0,4,9,0,6,10,12,2,3] [] Required := by
  refine splitGap ?_ step435385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435386⟩, True.intro⟩, True.intro⟩, step435387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362981 : Forces 13 101 14 [1,7,11,0,4,9,0,6,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411115
  decide +kernel

theorem step278817 : Forces 13 101 13 [1,7,11,0,4,9,0,6,10,12,2,3] [] Required := by
  refine advance 4 6 ?_ step362981
  decide +kernel

theorem step190907 : Forces 13 101 12 [1,7,11,0,4,9,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278815⟩, True.intro⟩, True.intro⟩, step278816⟩, True.intro⟩, True.intro⟩, step278817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278818 : Forces 13 101 13 [1,7,0,11,4,9,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278819 : Forces 13 101 13 [1,7,12,11,4,9,0,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278820 : Forces 13 101 13 [1,7,0,11,4,9,12,6,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278821 : Forces 13 101 13 [1,7,0,11,4,9,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step190908 : Forces 13 101 12 [1,7,0,11,4,9,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278820⟩, True.intro⟩, True.intro⟩, step278821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278822 : Forces 13 101 13 [1,7,0,0,4,9,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278823 : Forces 13 101 13 [1,7,12,0,4,9,11,6,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step278824 : Forces 13 101 13 [1,7,0,12,4,9,11,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step278825 : Forces 13 101 13 [1,7,0,0,4,9,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190909 : Forces 13 101 12 [1,7,0,0,4,9,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278823⟩, step278824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190910 : Forces 13 101 12 [1,7,0,0,4,9,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119938 : Forces 13 101 11 [1,7,0,0,4,9,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step190906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190907⟩, step190908⟩, True.intro⟩, True.intro⟩, step190909⟩, True.intro⟩, True.intro⟩, step190910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190911 : Forces 13 101 12 [1,7,0,0,4,9,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step411116 : Forces 13 101 15 [1,7,11,0,4,9,0,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step411117 : Forces 13 101 15 [1,7,11,14,4,9,0,6,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step445626 : Forces 13 101 17 [1,7,11,0,4,9,14,6,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445627 : Forces 13 101 17 [1,7,11,16,4,9,14,6,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step449525 : Forces 13 101 18 [1,7,11,0,4,9,14,6,16,10,2,3] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449526 : Forces 13 101 18 [1,7,11,17,4,9,14,6,16,10,2,3] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step445628 : Forces 13 101 17 [1,7,11,0,4,9,14,6,16,10,2,3] [] Required := by
  refine splitGap ?_ step449525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435388 : Forces 13 101 16 [1,7,11,0,4,9,14,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step445626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411118 : Forces 13 101 15 [1,7,11,0,4,9,14,6,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435388
  decide +kernel

theorem step445629 : Forces 13 101 17 [1,7,11,0,4,9,0,6,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445630 : Forces 13 101 17 [1,7,11,16,4,9,0,6,14,10,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step445631 : Forces 13 101 17 [1,7,11,0,4,9,16,6,14,10,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step435389 : Forces 13 101 16 [1,7,11,0,4,9,0,6,14,10,2,3] [] Required := by
  refine splitGap ?_ step445629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445630⟩, True.intro⟩, True.intro⟩, step445631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411119 : Forces 13 101 15 [1,7,11,0,4,9,0,6,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435389
  decide +kernel

theorem step362982 : Forces 13 101 14 [1,7,11,0,4,9,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step411116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411117⟩, True.intro⟩, True.intro⟩, step411118⟩, True.intro⟩, step411119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278826 : Forces 13 101 13 [1,7,11,0,4,9,0,6,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step362982
  decide +kernel

theorem step190912 : Forces 13 101 12 [1,7,11,0,4,9,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step278826
  decide +kernel

theorem step190913 : Forces 13 101 12 [1,7,0,11,4,9,0,6,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190914 : Forces 13 101 12 [1,7,0,0,4,9,11,6,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step190915 : Forces 13 101 12 [1,7,0,0,4,9,0,6,11,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step119939 : Forces 13 101 11 [1,7,0,0,4,9,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step190911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190912⟩, step190913⟩, True.intro⟩, True.intro⟩, step190914⟩, True.intro⟩, step190915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65203 : Forces 13 101 10 [1,7,0,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119935⟩, step119936⟩, True.intro⟩, True.intro⟩, step119937⟩, True.intro⟩, step119938⟩, step119939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119940 : Forces 13 101 11 [1,7,0,0,4,0,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step190916 : Forces 13 101 12 [1,7,10,0,4,0,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190917 : Forces 13 101 12 [1,7,10,11,4,0,9,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190918 : Forces 13 101 12 [1,7,10,0,4,11,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step190919 : Forces 13 101 12 [1,7,10,0,4,0,9,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278827 : Forces 13 101 13 [1,7,10,0,4,0,9,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step278828 : Forces 13 101 13 [1,7,10,12,4,0,9,6,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278829 : Forces 13 101 13 [1,7,10,0,4,12,9,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step278830 : Forces 13 101 13 [1,7,10,0,4,0,9,6,12,11,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step190920 : Forces 13 101 12 [1,7,10,0,4,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step278827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278828⟩, True.intro⟩, step278829⟩, True.intro⟩, True.intro⟩, step278830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119941 : Forces 13 101 11 [1,7,10,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190917⟩, True.intro⟩, step190918⟩, True.intro⟩, True.intro⟩, step190919⟩, step190920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190921 : Forces 13 101 12 [1,7,0,10,4,0,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278831 : Forces 13 101 13 [1,7,11,10,4,0,9,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278832 : Forces 13 101 13 [1,7,11,10,4,12,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step278833 : Forces 13 101 13 [1,7,11,10,4,0,9,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step278834 : Forces 13 101 13 [1,7,11,10,4,0,9,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190922 : Forces 13 101 12 [1,7,11,10,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278832⟩, True.intro⟩, True.intro⟩, step278833⟩, step278834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190923 : Forces 13 101 12 [1,7,0,10,4,11,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step278835 : Forces 13 101 13 [1,7,0,10,4,0,9,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278836 : Forces 13 101 13 [1,7,12,10,4,0,9,6,11,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step278837 : Forces 13 101 13 [1,7,0,10,4,12,9,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step278838 : Forces 13 101 13 [1,7,0,10,4,0,9,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190924 : Forces 13 101 12 [1,7,0,10,4,0,9,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278836⟩, True.intro⟩, True.intro⟩, step278837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278839 : Forces 13 101 13 [1,7,0,10,4,0,9,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step449527 : Forces 13 101 18 [1,7,12,10,4,0,9,6,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step449528 : Forces 13 101 18 [1,7,12,10,4,17,9,6,0,11,2,3] [] Required := by
  refine collision 2 5 5 7 26 ?_
  decide +kernel

theorem step449529 : Forces 13 101 18 [1,7,12,10,4,0,9,6,17,11,2,3] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step445632 : Forces 13 101 17 [1,7,12,10,4,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step449527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449528⟩, True.intro⟩, True.intro⟩, step449529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435390 : Forces 13 101 16 [1,7,12,10,4,0,9,6,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445632
  decide +kernel

theorem step411120 : Forces 13 101 15 [1,7,12,10,4,0,9,6,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step435390
  decide +kernel

theorem step362983 : Forces 13 101 14 [1,7,12,10,4,0,9,6,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step411120
  decide +kernel

theorem step278840 : Forces 13 101 13 [1,7,12,10,4,0,9,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362983
  decide +kernel

theorem step278841 : Forces 13 101 13 [1,7,0,10,4,12,9,6,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step278842 : Forces 13 101 13 [1,7,0,10,4,0,9,6,12,11,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step190925 : Forces 13 101 12 [1,7,0,10,4,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step278839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278840⟩, True.intro⟩, True.intro⟩, step278841⟩, True.intro⟩, True.intro⟩, step278842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119942 : Forces 13 101 11 [1,7,0,10,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190922⟩, True.intro⟩, True.intro⟩, step190923⟩, True.intro⟩, True.intro⟩, step190924⟩, step190925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190926 : Forces 13 101 12 [1,7,0,0,4,10,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190927 : Forces 13 101 12 [1,7,11,0,4,10,9,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step190928 : Forces 13 101 12 [1,7,0,11,4,10,9,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step278843 : Forces 13 101 13 [1,7,0,0,4,10,9,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278844 : Forces 13 101 13 [1,7,12,0,4,10,9,6,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step278845 : Forces 13 101 13 [1,7,0,12,4,10,9,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step278846 : Forces 13 101 13 [1,7,0,0,4,10,9,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190929 : Forces 13 101 12 [1,7,0,0,4,10,9,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278844⟩, step278845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278847 : Forces 13 101 13 [1,7,0,0,4,10,9,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step278848 : Forces 13 101 13 [1,7,12,0,4,10,9,6,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step278849 : Forces 13 101 13 [1,7,0,12,4,10,9,6,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278850 : Forces 13 101 13 [1,7,0,0,4,10,9,6,12,11,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step190930 : Forces 13 101 12 [1,7,0,0,4,10,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step278847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278848⟩, step278849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119943 : Forces 13 101 11 [1,7,0,0,4,10,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190927⟩, step190928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190929⟩, step190930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190931 : Forces 13 101 12 [1,7,0,0,4,0,9,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step278851 : Forces 13 101 13 [1,7,11,0,4,0,9,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278852 : Forces 13 101 13 [1,7,11,12,4,0,9,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step278853 : Forces 13 101 13 [1,7,11,0,4,12,9,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step278854 : Forces 13 101 13 [1,7,11,0,4,0,9,6,10,12,2,3] [] Required := by
  refine priced 10002 [(75,p 0x4c831478c41852082902),(373,p 0x4c831478a41852082902),(74,p 0x44831478a41852082902),(299,p 0x44831468a41852082902),(75,p 0x22418a34520c2904),(149,p 0x3c73143108),(373,p 0x3c73142908),(149,p 0x3c63142908)] ?_
  decide +kernel

theorem step190932 : Forces 13 101 12 [1,7,11,0,4,0,9,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278852⟩, True.intro⟩, step278853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190933 : Forces 13 101 12 [1,7,0,11,4,0,9,6,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190934 : Forces 13 101 12 [1,7,0,0,4,11,9,6,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step190935 : Forces 13 101 12 [1,7,0,0,4,0,9,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119944 : Forces 13 101 11 [1,7,0,0,4,0,9,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step190931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190932⟩, step190933⟩, True.intro⟩, step190934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119945 : Forces 13 101 11 [1,7,0,0,4,0,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step65204 : Forces 13 101 10 [1,7,0,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119941⟩, step119942⟩, True.intro⟩, step119943⟩, True.intro⟩, True.intro⟩, step119944⟩, step119945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119946 : Forces 13 101 11 [1,7,0,0,4,0,0,6,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step190936 : Forces 13 101 12 [1,7,10,0,4,0,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190937 : Forces 13 101 12 [1,7,10,11,4,0,0,6,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step190938 : Forces 13 101 12 [1,7,10,0,4,11,0,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step190939 : Forces 13 101 12 [1,7,10,0,4,0,11,6,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step190940 : Forces 13 101 12 [1,7,10,0,4,0,0,6,9,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] ?_
  decide +kernel

theorem step119947 : Forces 13 101 11 [1,7,10,0,4,0,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step190936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190937⟩, True.intro⟩, step190938⟩, step190939⟩, True.intro⟩, True.intro⟩, step190940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190941 : Forces 13 101 12 [1,7,0,10,4,0,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190942 : Forces 13 101 12 [1,7,11,10,4,0,0,6,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step190943 : Forces 13 101 12 [1,7,0,10,4,11,0,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step278855 : Forces 13 101 13 [1,7,0,10,4,0,11,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278856 : Forces 13 101 13 [1,7,12,10,4,0,11,6,9,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step278857 : Forces 13 101 13 [1,7,0,10,4,12,11,6,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step278858 : Forces 13 101 13 [1,7,0,10,4,0,11,6,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190944 : Forces 13 101 12 [1,7,0,10,4,0,11,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step278855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278856⟩, True.intro⟩, True.intro⟩, step278857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190945 : Forces 13 101 12 [1,7,0,10,4,0,0,6,9,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step119948 : Forces 13 101 11 [1,7,0,10,4,0,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step190941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190942⟩, True.intro⟩, True.intro⟩, step190943⟩, step190944⟩, True.intro⟩, True.intro⟩, step190945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190946 : Forces 13 101 12 [1,7,0,0,4,10,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step278859 : Forces 13 101 13 [1,7,11,0,4,10,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278860 : Forces 13 101 13 [1,7,11,12,4,10,0,6,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278861 : Forces 13 101 13 [1,7,11,0,4,10,12,6,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step278862 : Forces 13 101 13 [1,7,11,0,4,10,0,6,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190947 : Forces 13 101 12 [1,7,11,0,4,10,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step278859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278860⟩, True.intro⟩, True.intro⟩, step278861⟩, True.intro⟩, True.intro⟩, step278862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190948 : Forces 13 101 12 [1,7,0,11,4,10,0,6,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step278863 : Forces 13 101 13 [1,7,0,0,4,10,11,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362984 : Forces 13 101 14 [1,7,12,0,4,10,11,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362985 : Forces 13 101 14 [1,7,12,13,4,10,11,6,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362986 : Forces 13 101 14 [1,7,12,0,4,10,11,6,9,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step278864 : Forces 13 101 13 [1,7,12,0,4,10,11,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step362984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278865 : Forces 13 101 13 [1,7,0,12,4,10,11,6,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step278866 : Forces 13 101 13 [1,7,0,0,4,10,11,6,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190949 : Forces 13 101 12 [1,7,0,0,4,10,11,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step278863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278864⟩, step278865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190950 : Forces 13 101 12 [1,7,0,0,4,10,0,6,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step119949 : Forces 13 101 11 [1,7,0,0,4,10,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step190946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190947⟩, step190948⟩, True.intro⟩, True.intro⟩, step190949⟩, True.intro⟩, True.intro⟩, step190950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190951 : Forces 13 101 12 [1,7,0,0,4,0,10,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step278867 : Forces 13 101 13 [1,7,11,0,4,0,10,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278868 : Forces 13 101 13 [1,7,11,12,4,0,10,6,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278869 : Forces 13 101 13 [1,7,11,0,4,12,10,6,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step278870 : Forces 13 101 13 [1,7,11,0,4,0,10,6,9,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step190952 : Forces 13 101 12 [1,7,11,0,4,0,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step278867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278868⟩, True.intro⟩, step278869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190953 : Forces 13 101 12 [1,7,0,11,4,0,10,6,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step190954 : Forces 13 101 12 [1,7,0,0,4,11,10,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step190955 : Forces 13 101 12 [1,7,0,0,4,0,10,6,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119950 : Forces 13 101 11 [1,7,0,0,4,0,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step190951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190952⟩, step190953⟩, True.intro⟩, step190954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119951 : Forces 13 101 11 [1,7,0,0,4,0,0,6,9,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65205 : Forces 13 101 10 [1,7,0,0,4,0,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step119946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119947⟩, step119948⟩, True.intro⟩, step119949⟩, step119950⟩, True.intro⟩, True.intro⟩, step119951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119952 : Forces 13 101 11 [1,7,0,0,4,0,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step119953 : Forces 13 101 11 [1,7,10,0,4,0,0,6,0,9,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468a41852082902),(1333,p 0x99294113463142908),(1333,p 0x1294913463142108)] ?_
  decide +kernel

theorem step119954 : Forces 13 101 11 [1,7,0,10,4,0,0,6,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119955 : Forces 13 101 11 [1,7,0,0,4,10,0,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step278871 : Forces 13 101 13 [1,7,0,0,4,0,10,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step362987 : Forces 13 101 14 [1,7,12,0,4,0,10,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step435391 : Forces 13 101 16 [1,7,12,13,4,0,10,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435392 : Forces 13 101 16 [1,7,12,13,4,15,10,6,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step435393 : Forces 13 101 16 [1,7,12,13,4,0,10,6,15,9,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step411121 : Forces 13 101 15 [1,7,12,13,4,0,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435392⟩, True.intro⟩, True.intro⟩, step435393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362988 : Forces 13 101 14 [1,7,12,13,4,0,10,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411121
  decide +kernel

theorem step435394 : Forces 13 101 16 [1,7,12,0,4,13,10,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step435395 : Forces 13 101 16 [1,7,12,15,4,13,10,6,0,9,2,3] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step435396 : Forces 13 101 16 [1,7,12,0,4,13,10,6,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step411122 : Forces 13 101 15 [1,7,12,0,4,13,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362989 : Forces 13 101 14 [1,7,12,0,4,13,10,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411122
  decide +kernel

theorem step362990 : Forces 13 101 14 [1,7,12,0,4,0,10,6,13,9,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step278872 : Forces 13 101 13 [1,7,12,0,4,0,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step362987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362988⟩, True.intro⟩, step362989⟩, True.intro⟩, True.intro⟩, step362990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278873 : Forces 13 101 13 [1,7,0,12,4,0,10,6,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278874 : Forces 13 101 13 [1,7,0,0,4,12,10,6,0,9,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step278875 : Forces 13 101 13 [1,7,0,0,4,0,10,6,12,9,2,3] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step190956 : Forces 13 101 12 [1,7,0,0,4,0,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step278871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278872⟩, step278873⟩, True.intro⟩, step278874⟩, True.intro⟩, True.intro⟩, step278875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119956 : Forces 13 101 11 [1,7,0,0,4,0,10,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190956
  decide +kernel

theorem step119957 : Forces 13 101 11 [1,7,0,0,4,0,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step65206 : Forces 13 101 10 [1,7,0,0,4,0,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step119952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119953⟩, step119954⟩, True.intro⟩, step119955⟩, step119956⟩, True.intro⟩, step119957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
