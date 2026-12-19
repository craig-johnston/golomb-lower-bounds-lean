import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98703 : Forces 13 101 10 [2,4,0,0,1,0,0,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164696 : Forces 13 101 11 [2,4,9,0,1,0,0,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164697 : Forces 13 101 11 [2,4,9,10,1,0,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step164698 : Forces 13 101 11 [2,4,9,0,1,10,0,7,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x1964a4a0990730839468c41852082902),(3,p 0x5494a439ce)] ?_
  decide +kernel

theorem step251893 : Forces 13 101 12 [2,4,9,0,1,0,10,7,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251894 : Forces 13 101 12 [2,4,9,11,1,0,10,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step251895 : Forces 13 101 12 [2,4,9,0,1,11,10,7,0,0,5,3] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step348187 : Forces 13 101 13 [2,4,9,0,1,0,10,7,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348188 : Forces 13 101 13 [2,4,9,12,1,0,10,7,11,0,5,3] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step348189 : Forces 13 101 13 [2,4,9,0,1,12,10,7,11,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348190 : Forces 13 101 13 [2,4,9,0,1,0,10,7,11,12,5,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step251896 : Forces 13 101 12 [2,4,9,0,1,0,10,7,11,0,5,3] [] Required := by
  refine splitGap ?_ step348187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348188⟩, True.intro⟩, step348189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251897 : Forces 13 101 12 [2,4,9,0,1,0,10,7,0,11,5,3] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step164699 : Forces 13 101 11 [2,4,9,0,1,0,10,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step251893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251894⟩, True.intro⟩, step251895⟩, True.intro⟩, True.intro⟩, step251896⟩, step251897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251898 : Forces 13 101 12 [2,4,9,0,1,0,0,7,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step251899 : Forces 13 101 12 [2,4,9,11,1,0,0,7,10,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step251900 : Forces 13 101 12 [2,4,9,0,1,11,0,7,10,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step348191 : Forces 13 101 13 [2,4,9,0,1,0,11,7,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348192 : Forces 13 101 13 [2,4,9,12,1,0,11,7,10,0,5,3] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step348193 : Forces 13 101 13 [2,4,9,0,1,12,11,7,10,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348194 : Forces 13 101 13 [2,4,9,0,1,0,11,7,10,12,5,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step251901 : Forces 13 101 12 [2,4,9,0,1,0,11,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step348191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348192⟩, True.intro⟩, step348193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251902 : Forces 13 101 12 [2,4,9,0,1,0,0,7,10,11,5,3] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step164700 : Forces 13 101 11 [2,4,9,0,1,0,0,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step251898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251899⟩, True.intro⟩, step251900⟩, step251901⟩, True.intro⟩, True.intro⟩, step251902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164701 : Forces 13 101 11 [2,4,9,0,1,0,0,7,0,10,5,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step98704 : Forces 13 101 10 [2,4,9,0,1,0,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step164696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164697⟩, True.intro⟩, step164698⟩, step164699⟩, True.intro⟩, step164700⟩, step164701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98705 : Forces 13 101 10 [2,4,0,9,1,0,0,7,0,0,5,3] [] Required := by
  refine priced 28 [(1,p 0x32c9894134c8314418834518828c2),(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step251903 : Forces 13 101 12 [2,4,0,0,1,9,0,7,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348195 : Forces 13 101 13 [2,4,11,0,1,9,0,7,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348196 : Forces 13 101 13 [2,4,11,12,1,9,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348197 : Forces 13 101 13 [2,4,11,0,1,9,12,7,0,0,5,3] [] Required := by
  refine priced 10004 [(417,p 0xcb26250252712930949488c41862083102),(2083,p 0x194c94a02908)] ?_
  decide +kernel

theorem step403330 : Forces 13 101 14 [2,4,11,0,1,9,0,7,12,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403331 : Forces 13 101 14 [2,4,11,13,1,9,0,7,12,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431806 : Forces 13 101 15 [2,4,11,0,1,9,13,7,12,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431807 : Forces 13 101 15 [2,4,11,14,1,9,13,7,12,0,5,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step431808 : Forces 13 101 15 [2,4,11,0,1,9,13,7,12,14,5,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step403332 : Forces 13 101 14 [2,4,11,0,1,9,13,7,12,0,5,3] [] Required := by
  refine splitGap ?_ step431806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431809 : Forces 13 101 15 [2,4,11,0,1,9,0,7,12,13,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step431810 : Forces 13 101 15 [2,4,11,14,1,9,0,7,12,13,5,3] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step431811 : Forces 13 101 15 [2,4,11,0,1,9,14,7,12,13,5,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step403333 : Forces 13 101 14 [2,4,11,0,1,9,0,7,12,13,5,3] [] Required := by
  refine splitGap ?_ step431809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431810⟩, True.intro⟩, True.intro⟩, step431811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348198 : Forces 13 101 13 [2,4,11,0,1,9,0,7,12,0,5,3] [] Required := by
  refine splitGap ?_ step403330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403331⟩, True.intro⟩, True.intro⟩, step403332⟩, True.intro⟩, True.intro⟩, step403333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348199 : Forces 13 101 13 [2,4,11,0,1,9,0,7,0,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step251904 : Forces 13 101 12 [2,4,11,0,1,9,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step348195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348196⟩, True.intro⟩, True.intro⟩, step348197⟩, True.intro⟩, step348198⟩, step348199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251905 : Forces 13 101 12 [2,4,0,11,1,9,0,7,0,0,5,3] [] Required := by
  refine priced 9999 [(533,p 0x1964c4a0a94730939441c834618830c2),(267,p 0x1964c4a0992730839439c834618830c2),(133,p 0xcaa4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step348200 : Forces 13 101 13 [2,4,0,0,1,9,11,7,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step348201 : Forces 13 101 13 [2,4,12,0,1,9,11,7,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step348202 : Forces 13 101 13 [2,4,0,12,1,9,11,7,0,0,5,3] [] Required := by
  refine priced 10000 [(294,p 0x65931281493894984a4a34518828c2),(588,p 0x1964b4a04a4e2c518828c2),(589,p 0xcaa4a501c318818c2)] ?_
  decide +kernel

theorem step403334 : Forces 13 101 14 [2,4,0,0,1,9,11,7,12,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403335 : Forces 13 101 14 [2,4,13,0,1,9,11,7,12,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step403336 : Forces 13 101 14 [2,4,0,13,1,9,11,7,12,0,5,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403337 : Forces 13 101 14 [2,4,0,0,1,9,11,7,12,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348203 : Forces 13 101 13 [2,4,0,0,1,9,11,7,12,0,5,3] [] Required := by
  refine splitGap ?_ step403334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403335⟩, step403336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348204 : Forces 13 101 13 [2,4,0,0,1,9,11,7,0,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step251906 : Forces 13 101 12 [2,4,0,0,1,9,11,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step348200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348201⟩, step348202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348203⟩, step348204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348205 : Forces 13 101 13 [2,4,0,0,1,9,0,7,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348206 : Forces 13 101 13 [2,4,12,0,1,9,0,7,11,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step348207 : Forces 13 101 13 [2,4,0,12,1,9,0,7,11,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step403338 : Forces 13 101 14 [2,4,0,0,1,9,12,7,11,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403339 : Forces 13 101 14 [2,4,13,0,1,9,12,7,11,0,5,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step403340 : Forces 13 101 14 [2,4,0,13,1,9,12,7,11,0,5,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403341 : Forces 13 101 14 [2,4,0,0,1,9,12,7,11,13,5,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step348208 : Forces 13 101 13 [2,4,0,0,1,9,12,7,11,0,5,3] [] Required := by
  refine splitGap ?_ step403338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403339⟩, step403340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403342 : Forces 13 101 14 [2,4,0,0,1,9,0,7,11,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403343 : Forces 13 101 14 [2,4,13,0,1,9,0,7,11,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step403344 : Forces 13 101 14 [2,4,0,13,1,9,0,7,11,12,5,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step403345 : Forces 13 101 14 [2,4,0,0,1,9,13,7,11,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step348209 : Forces 13 101 13 [2,4,0,0,1,9,0,7,11,12,5,3] [] Required := by
  refine splitGap ?_ step403342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403343⟩, step403344⟩, True.intro⟩, True.intro⟩, step403345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251907 : Forces 13 101 12 [2,4,0,0,1,9,0,7,11,0,5,3] [] Required := by
  refine splitGap ?_ step348205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348206⟩, step348207⟩, True.intro⟩, True.intro⟩, step348208⟩, True.intro⟩, True.intro⟩, step348209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348210 : Forces 13 101 13 [2,4,0,0,1,9,0,7,0,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348211 : Forces 13 101 13 [2,4,12,0,1,9,0,7,0,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step348212 : Forces 13 101 13 [2,4,0,12,1,9,0,7,0,11,5,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step348213 : Forces 13 101 13 [2,4,0,0,1,9,12,7,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348214 : Forces 13 101 13 [2,4,0,0,1,9,0,7,12,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step251908 : Forces 13 101 12 [2,4,0,0,1,9,0,7,0,11,5,3] [] Required := by
  refine splitGap ?_ step348210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348211⟩, step348212⟩, True.intro⟩, True.intro⟩, step348213⟩, True.intro⟩, step348214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164702 : Forces 13 101 11 [2,4,0,0,1,9,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step251903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251904⟩, step251905⟩, True.intro⟩, True.intro⟩, step251906⟩, True.intro⟩, step251907⟩, step251908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98706 : Forces 13 101 10 [2,4,0,0,1,9,0,7,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step164702
  decide +kernel

theorem step164703 : Forces 13 101 11 [2,4,0,0,1,0,9,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164704 : Forces 13 101 11 [2,4,10,0,1,0,9,7,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step164705 : Forces 13 101 11 [2,4,0,10,1,0,9,7,0,0,5,3] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step164706 : Forces 13 101 11 [2,4,0,0,1,10,9,7,0,0,5,3] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step251909 : Forces 13 101 12 [2,4,0,0,1,0,9,7,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step251910 : Forces 13 101 12 [2,4,11,0,1,0,9,7,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step251911 : Forces 13 101 12 [2,4,0,11,1,0,9,7,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251912 : Forces 13 101 12 [2,4,0,0,1,11,9,7,10,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x326292314814a38f34518828c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step251913 : Forces 13 101 12 [2,4,0,0,1,0,9,7,10,11,5,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step164707 : Forces 13 101 11 [2,4,0,0,1,0,9,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step251909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251910⟩, step251911⟩, True.intro⟩, step251912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251914 : Forces 13 101 12 [2,4,0,0,1,0,9,7,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251915 : Forces 13 101 12 [2,4,11,0,1,0,9,7,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step251916 : Forces 13 101 12 [2,4,0,11,1,0,9,7,0,10,5,3] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step403346 : Forces 13 101 14 [2,4,0,0,1,11,9,7,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step403347 : Forces 13 101 14 [2,4,13,0,1,11,9,7,0,10,5,3] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step403348 : Forces 13 101 14 [2,4,0,13,1,11,9,7,0,10,5,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step403349 : Forces 13 101 14 [2,4,0,0,1,11,9,7,13,10,5,3] [] Required := by
  refine collision 4 8 8 11 28 ?_
  decide +kernel

theorem step348215 : Forces 13 101 13 [2,4,0,0,1,11,9,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step403346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403347⟩, step403348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251917 : Forces 13 101 12 [2,4,0,0,1,11,9,7,0,10,5,3] [] Required := by
  refine advance 4 6 ?_ step348215
  decide +kernel

theorem step251918 : Forces 13 101 12 [2,4,0,0,1,0,9,7,11,10,5,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step164708 : Forces 13 101 11 [2,4,0,0,1,0,9,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step251914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251915⟩, step251916⟩, True.intro⟩, step251917⟩, True.intro⟩, True.intro⟩, step251918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98707 : Forces 13 101 10 [2,4,0,0,1,0,9,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step164703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164704⟩, step164705⟩, True.intro⟩, step164706⟩, True.intro⟩, True.intro⟩, step164707⟩, step164708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164709 : Forces 13 101 11 [2,4,0,0,1,0,0,7,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step164710 : Forces 13 101 11 [2,4,10,0,1,0,0,7,9,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step164711 : Forces 13 101 11 [2,4,0,10,1,0,0,7,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step348216 : Forces 13 101 13 [2,4,0,0,1,10,0,7,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348217 : Forces 13 101 13 [2,4,12,0,1,10,0,7,9,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step348218 : Forces 13 101 13 [2,4,0,12,1,10,0,7,9,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step348219 : Forces 13 101 13 [2,4,0,0,1,10,12,7,9,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step403350 : Forces 13 101 14 [2,4,0,0,1,10,0,7,9,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403351 : Forces 13 101 14 [2,4,13,0,1,10,0,7,9,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step403352 : Forces 13 101 14 [2,4,0,13,1,10,0,7,9,12,5,3] [] Required := by
  refine priced 9996 [(208,p 0xc94730939441c834618830c2),(625,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step403353 : Forces 13 101 14 [2,4,0,0,1,10,13,7,9,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step348220 : Forces 13 101 13 [2,4,0,0,1,10,0,7,9,12,5,3] [] Required := by
  refine splitGap ?_ step403350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403351⟩, step403352⟩, True.intro⟩, True.intro⟩, step403353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251919 : Forces 13 101 12 [2,4,0,0,1,10,0,7,9,0,5,3] [] Required := by
  refine splitGap ?_ step348216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348217⟩, step348218⟩, True.intro⟩, True.intro⟩, step348219⟩, True.intro⟩, True.intro⟩, step348220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164712 : Forces 13 101 11 [2,4,0,0,1,10,0,7,9,0,5,3] [] Required := by
  refine advance 4 6 ?_ step251919
  decide +kernel

theorem step164713 : Forces 13 101 11 [2,4,0,0,1,0,10,7,9,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164714 : Forces 13 101 11 [2,4,0,0,1,0,0,7,9,10,5,3] [] Required := by
  refine priced 5001 [(513,p 0x2a890628d2c518828c2),(128,p 0x26890628d1c318818c2)] ?_
  decide +kernel

theorem step98708 : Forces 13 101 10 [2,4,0,0,1,0,0,7,9,0,5,3] [] Required := by
  refine splitGap ?_ step164709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164710⟩, step164711⟩, True.intro⟩, step164712⟩, step164713⟩, True.intro⟩, True.intro⟩, step164714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164715 : Forces 13 101 11 [2,4,0,0,1,0,0,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164716 : Forces 13 101 11 [2,4,10,0,1,0,0,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step164717 : Forces 13 101 11 [2,4,0,10,1,0,0,7,0,9,5,3] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348221 : Forces 13 101 13 [2,4,0,0,1,10,0,7,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348222 : Forces 13 101 13 [2,4,12,0,1,10,0,7,0,9,5,3] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step348223 : Forces 13 101 13 [2,4,0,12,1,10,0,7,0,9,5,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step403354 : Forces 13 101 14 [2,4,0,0,1,10,12,7,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step403355 : Forces 13 101 14 [2,4,13,0,1,10,12,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403356 : Forces 13 101 14 [2,4,0,13,1,10,12,7,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step403357 : Forces 13 101 14 [2,4,0,0,1,10,12,7,13,9,5,3] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step348224 : Forces 13 101 13 [2,4,0,0,1,10,12,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step403354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403355⟩, step403356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403358 : Forces 13 101 14 [2,4,0,0,1,10,0,7,12,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403359 : Forces 13 101 14 [2,4,13,0,1,10,0,7,12,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403360 : Forces 13 101 14 [2,4,0,13,1,10,0,7,12,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step444398 : Forces 13 101 16 [2,4,0,0,1,10,13,7,12,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step444399 : Forces 13 101 16 [2,4,15,0,1,10,13,7,12,9,5,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step444400 : Forces 13 101 16 [2,4,0,15,1,10,13,7,12,9,5,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step431812 : Forces 13 101 15 [2,4,0,0,1,10,13,7,12,9,5,3] [] Required := by
  refine splitGap ?_ step444398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444399⟩, step444400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403361 : Forces 13 101 14 [2,4,0,0,1,10,13,7,12,9,5,3] [] Required := by
  refine advance 9 11 ?_ step431812
  decide +kernel

theorem step348225 : Forces 13 101 13 [2,4,0,0,1,10,0,7,12,9,5,3] [] Required := by
  refine splitGap ?_ step403358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403359⟩, step403360⟩, True.intro⟩, True.intro⟩, step403361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251920 : Forces 13 101 12 [2,4,0,0,1,10,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step348221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348222⟩, step348223⟩, True.intro⟩, True.intro⟩, step348224⟩, True.intro⟩, step348225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164718 : Forces 13 101 11 [2,4,0,0,1,10,0,7,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step251920
  decide +kernel

theorem step164719 : Forces 13 101 11 [2,4,0,0,1,0,10,7,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164720 : Forces 13 101 11 [2,4,0,0,1,0,0,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step98709 : Forces 13 101 10 [2,4,0,0,1,0,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step164715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164716⟩, step164717⟩, True.intro⟩, step164718⟩, step164719⟩, True.intro⟩, step164720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48313 : Forces 13 101 9 [2,4,0,0,1,0,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step98703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98704⟩, step98705⟩, True.intro⟩, step98706⟩, step98707⟩, True.intro⟩, step98708⟩, step98709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21129 : Forces 13 101 8 [2,4,0,0,1,0,0,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48313
  decide +kernel

end Pure13L101
