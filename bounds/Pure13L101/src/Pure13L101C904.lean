import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32797 : Forces 13 101 9 [1,3,0,6,7,0,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step32798 : Forces 13 101 9 [1,3,8,6,7,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step32799 : Forces 13 101 9 [1,3,0,6,7,8,0,5,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step32800 : Forces 13 101 9 [1,3,0,6,7,0,8,5,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step32801 : Forces 13 101 9 [1,3,0,6,7,0,0,5,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step70285 : Forces 13 101 10 [1,3,0,6,7,0,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70286 : Forces 13 101 10 [1,3,9,6,7,0,0,5,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step70287 : Forces 13 101 10 [1,3,0,6,7,9,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step127875 : Forces 13 101 11 [1,3,0,6,7,0,9,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127876 : Forces 13 101 11 [1,3,10,6,7,0,9,5,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step127877 : Forces 13 101 11 [1,3,0,6,7,10,9,5,0,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127878 : Forces 13 101 11 [1,3,0,6,7,0,9,5,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step202329 : Forces 13 101 12 [1,3,0,6,7,0,9,5,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202330 : Forces 13 101 12 [1,3,11,6,7,0,9,5,0,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step202331 : Forces 13 101 12 [1,3,0,6,7,11,9,5,0,8,10,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step202332 : Forces 13 101 12 [1,3,0,6,7,0,9,5,11,8,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step127879 : Forces 13 101 11 [1,3,0,6,7,0,9,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step202329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202330⟩, True.intro⟩, True.intro⟩, step202331⟩, True.intro⟩, True.intro⟩, step202332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70288 : Forces 13 101 10 [1,3,0,6,7,0,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step127875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127876⟩, True.intro⟩, True.intro⟩, step127877⟩, True.intro⟩, True.intro⟩, step127878⟩, True.intro⟩, step127879⟩, True.intro⟩
  decide +kernel

theorem step70289 : Forces 13 101 10 [1,3,0,6,7,0,0,5,9,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step127880 : Forces 13 101 11 [1,3,0,6,7,0,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step127881 : Forces 13 101 11 [1,3,10,6,7,0,0,5,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step127882 : Forces 13 101 11 [1,3,0,6,7,10,0,5,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step292841 : Forces 13 101 13 [1,3,0,6,7,0,10,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292842 : Forces 13 101 13 [1,3,12,6,7,0,10,5,0,8,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292843 : Forces 13 101 13 [1,3,0,6,7,12,10,5,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292844 : Forces 13 101 13 [1,3,0,6,7,0,10,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202333 : Forces 13 101 12 [1,3,0,6,7,0,10,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step292841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292842⟩, True.intro⟩, True.intro⟩, step292843⟩, True.intro⟩, True.intro⟩, step292844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127883 : Forces 13 101 11 [1,3,0,6,7,0,10,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202333
  decide +kernel

theorem step127884 : Forces 13 101 11 [1,3,0,6,7,0,0,5,10,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step70290 : Forces 13 101 10 [1,3,0,6,7,0,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step127880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127881⟩, True.intro⟩, True.intro⟩, step127882⟩, step127883⟩, True.intro⟩, step127884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32802 : Forces 13 101 9 [1,3,0,6,7,0,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70286⟩, True.intro⟩, True.intro⟩, step70287⟩, step70288⟩, True.intro⟩, step70289⟩, True.intro⟩, step70290⟩, True.intro⟩
  decide +kernel

theorem step70291 : Forces 13 101 10 [1,3,0,6,7,0,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70292 : Forces 13 101 10 [1,3,9,6,7,0,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step202334 : Forces 13 101 12 [1,3,0,6,7,9,0,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202335 : Forces 13 101 12 [1,3,11,6,7,9,0,5,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step202336 : Forces 13 101 12 [1,3,0,6,7,9,11,5,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step202337 : Forces 13 101 12 [1,3,0,6,7,9,0,5,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step292845 : Forces 13 101 13 [1,3,0,6,7,9,0,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step292846 : Forces 13 101 13 [1,3,12,6,7,9,0,5,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292847 : Forces 13 101 13 [1,3,0,6,7,9,12,5,0,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step415299 : Forces 13 101 15 [1,3,0,6,7,9,0,5,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step415300 : Forces 13 101 15 [1,3,14,6,7,9,0,5,12,11,8,2] [] Required := by
  refine collision 0 5 8 11 31 ?_
  decide +kernel

theorem step415301 : Forces 13 101 15 [1,3,0,6,7,9,14,5,12,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step371427 : Forces 13 101 14 [1,3,0,6,7,9,0,5,12,11,8,2] [] Required := by
  refine splitGap ?_ step415299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292848 : Forces 13 101 13 [1,3,0,6,7,9,0,5,12,11,8,2] [] Required := by
  refine advance 3 5 ?_ step371427
  decide +kernel

theorem step202338 : Forces 13 101 12 [1,3,0,6,7,9,0,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step292845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292847⟩, True.intro⟩, step292848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127885 : Forces 13 101 11 [1,3,0,6,7,9,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202336⟩, True.intro⟩, step202337⟩, step202338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70293 : Forces 13 101 10 [1,3,0,6,7,9,0,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127885
  decide +kernel

theorem step202339 : Forces 13 101 12 [1,3,0,6,7,0,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202340 : Forces 13 101 12 [1,3,11,6,7,0,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292849 : Forces 13 101 13 [1,3,0,6,7,11,9,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292850 : Forces 13 101 13 [1,3,12,6,7,11,9,5,0,0,8,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step292851 : Forces 13 101 13 [1,3,0,6,7,11,9,5,12,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step292852 : Forces 13 101 13 [1,3,0,6,7,11,9,5,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step202341 : Forces 13 101 12 [1,3,0,6,7,11,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step292849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292851⟩, step292852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292853 : Forces 13 101 13 [1,3,0,6,7,0,9,5,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292854 : Forces 13 101 13 [1,3,12,6,7,0,9,5,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step292855 : Forces 13 101 13 [1,3,0,6,7,12,9,5,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step292856 : Forces 13 101 13 [1,3,0,6,7,0,9,5,11,12,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202342 : Forces 13 101 12 [1,3,0,6,7,0,9,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step292853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292854⟩, True.intro⟩, True.intro⟩, step292855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292857 : Forces 13 101 13 [1,3,0,6,7,0,9,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292858 : Forces 13 101 13 [1,3,12,6,7,0,9,5,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292859 : Forces 13 101 13 [1,3,0,6,7,12,9,5,0,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step292860 : Forces 13 101 13 [1,3,0,6,7,0,9,5,12,11,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202343 : Forces 13 101 12 [1,3,0,6,7,0,9,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step292857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292858⟩, True.intro⟩, True.intro⟩, step292859⟩, True.intro⟩, True.intro⟩, step292860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127886 : Forces 13 101 11 [1,3,0,6,7,0,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202340⟩, True.intro⟩, True.intro⟩, step202341⟩, True.intro⟩, True.intro⟩, step202342⟩, step202343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70294 : Forces 13 101 10 [1,3,0,6,7,0,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127886
  decide +kernel

theorem step202344 : Forces 13 101 12 [1,3,0,6,7,0,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202345 : Forces 13 101 12 [1,3,11,6,7,0,0,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step292861 : Forces 13 101 13 [1,3,0,6,7,11,0,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step292862 : Forces 13 101 13 [1,3,12,6,7,11,0,5,9,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step292863 : Forces 13 101 13 [1,3,0,6,7,11,12,5,9,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step436885 : Forces 13 101 16 [1,3,0,6,7,11,0,5,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436886 : Forces 13 101 16 [1,3,15,6,7,11,0,5,9,12,8,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step436887 : Forces 13 101 16 [1,3,0,6,7,11,15,5,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step415302 : Forces 13 101 15 [1,3,0,6,7,11,0,5,9,12,8,2] [] Required := by
  refine splitGap ?_ step436885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371428 : Forces 13 101 14 [1,3,0,6,7,11,0,5,9,12,8,2] [] Required := by
  refine advance 7 9 ?_ step415302
  decide +kernel

theorem step292864 : Forces 13 101 13 [1,3,0,6,7,11,0,5,9,12,8,2] [] Required := by
  refine advance 3 5 ?_ step371428
  decide +kernel

theorem step202346 : Forces 13 101 12 [1,3,0,6,7,11,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step292861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292863⟩, True.intro⟩, True.intro⟩, step292864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292865 : Forces 13 101 13 [1,3,0,6,7,0,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292866 : Forces 13 101 13 [1,3,12,6,7,0,11,5,9,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step292867 : Forces 13 101 13 [1,3,0,6,7,12,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step292868 : Forces 13 101 13 [1,3,0,6,7,0,11,5,9,12,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202347 : Forces 13 101 12 [1,3,0,6,7,0,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step292865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292866⟩, True.intro⟩, True.intro⟩, step292867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202348 : Forces 13 101 12 [1,3,0,6,7,0,0,5,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step127887 : Forces 13 101 11 [1,3,0,6,7,0,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202345⟩, True.intro⟩, True.intro⟩, step202346⟩, step202347⟩, True.intro⟩, True.intro⟩, step202348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70295 : Forces 13 101 10 [1,3,0,6,7,0,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127887
  decide +kernel

theorem step202349 : Forces 13 101 12 [1,3,0,6,7,0,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step202350 : Forces 13 101 12 [1,3,11,6,7,0,0,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step292869 : Forces 13 101 13 [1,3,0,6,7,11,0,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step292870 : Forces 13 101 13 [1,3,12,6,7,11,0,5,0,9,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step292871 : Forces 13 101 13 [1,3,0,6,7,11,12,5,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step292872 : Forces 13 101 13 [1,3,0,6,7,11,0,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202351 : Forces 13 101 12 [1,3,0,6,7,11,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step292869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292871⟩, True.intro⟩, step292872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292873 : Forces 13 101 13 [1,3,0,6,7,0,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292874 : Forces 13 101 13 [1,3,12,6,7,0,11,5,0,9,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292875 : Forces 13 101 13 [1,3,0,6,7,12,11,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292876 : Forces 13 101 13 [1,3,0,6,7,0,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202352 : Forces 13 101 12 [1,3,0,6,7,0,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step292873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292874⟩, True.intro⟩, True.intro⟩, step292875⟩, True.intro⟩, True.intro⟩, step292876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292877 : Forces 13 101 13 [1,3,0,6,7,0,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step292878 : Forces 13 101 13 [1,3,12,6,7,0,0,5,11,9,8,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step292879 : Forces 13 101 13 [1,3,0,6,7,12,0,5,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292880 : Forces 13 101 13 [1,3,0,6,7,0,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202353 : Forces 13 101 12 [1,3,0,6,7,0,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step292877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292878⟩, True.intro⟩, True.intro⟩, step292879⟩, step292880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127888 : Forces 13 101 11 [1,3,0,6,7,0,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202350⟩, True.intro⟩, True.intro⟩, step202351⟩, step202352⟩, True.intro⟩, step202353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70296 : Forces 13 101 10 [1,3,0,6,7,0,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127888
  decide +kernel

theorem step32803 : Forces 13 101 9 [1,3,0,6,7,0,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70292⟩, True.intro⟩, True.intro⟩, step70293⟩, step70294⟩, True.intro⟩, step70295⟩, step70296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14581 : Forces 13 101 8 [1,3,0,6,7,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32798⟩, True.intro⟩, True.intro⟩, step32799⟩, step32800⟩, True.intro⟩, step32801⟩, step32802⟩, step32803⟩, True.intro⟩
  decide +kernel

theorem step32804 : Forces 13 101 9 [1,3,0,6,0,7,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32805 : Forces 13 101 9 [1,3,8,6,0,7,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step32806 : Forces 13 101 9 [1,3,0,6,8,7,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70297 : Forces 13 101 10 [1,3,0,6,0,7,8,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step70298 : Forces 13 101 10 [1,3,9,6,0,7,8,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step70299 : Forces 13 101 10 [1,3,0,6,9,7,8,5,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step70300 : Forces 13 101 10 [1,3,0,6,0,7,8,5,9,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step127889 : Forces 13 101 11 [1,3,0,6,0,7,8,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127890 : Forces 13 101 11 [1,3,10,6,0,7,8,5,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step127891 : Forces 13 101 11 [1,3,0,6,10,7,8,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127892 : Forces 13 101 11 [1,3,0,6,0,7,8,5,10,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step202354 : Forces 13 101 12 [1,3,0,6,0,7,8,5,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step202355 : Forces 13 101 12 [1,3,11,6,0,7,8,5,0,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step415303 : Forces 13 101 15 [1,3,0,6,11,7,8,5,0,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415304 : Forces 13 101 15 [1,3,14,6,11,7,8,5,0,9,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step415305 : Forces 13 101 15 [1,3,0,6,11,7,8,5,14,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371429 : Forces 13 101 14 [1,3,0,6,11,7,8,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step415303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292881 : Forces 13 101 13 [1,3,0,6,11,7,8,5,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step371429
  decide +kernel

theorem step202356 : Forces 13 101 12 [1,3,0,6,11,7,8,5,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step292881
  decide +kernel

theorem step202357 : Forces 13 101 12 [1,3,0,6,0,7,8,5,11,9,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step127893 : Forces 13 101 11 [1,3,0,6,0,7,8,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step202354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202355⟩, True.intro⟩, step202356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70301 : Forces 13 101 10 [1,3,0,6,0,7,8,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step127889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127890⟩, True.intro⟩, step127891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127892⟩, True.intro⟩, step127893⟩, True.intro⟩
  decide +kernel

theorem step127894 : Forces 13 101 11 [1,3,0,6,0,7,8,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step127895 : Forces 13 101 11 [1,3,10,6,0,7,8,5,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step127896 : Forces 13 101 11 [1,3,0,6,10,7,8,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step127897 : Forces 13 101 11 [1,3,0,6,0,7,8,5,10,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step292882 : Forces 13 101 13 [1,3,0,6,0,7,8,5,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step292883 : Forces 13 101 13 [1,3,12,6,0,7,8,5,0,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292884 : Forces 13 101 13 [1,3,0,6,12,7,8,5,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292885 : Forces 13 101 13 [1,3,0,6,0,7,8,5,12,10,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step202358 : Forces 13 101 12 [1,3,0,6,0,7,8,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step292882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292883⟩, True.intro⟩, step292884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127898 : Forces 13 101 11 [1,3,0,6,0,7,8,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202358
  decide +kernel

theorem step70302 : Forces 13 101 10 [1,3,0,6,0,7,8,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step127894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127895⟩, True.intro⟩, step127896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127897⟩, step127898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32807 : Forces 13 101 9 [1,3,0,6,0,7,8,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70298⟩, True.intro⟩, step70299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70300⟩, step70301⟩, step70302⟩, True.intro⟩
  decide +kernel

theorem step70303 : Forces 13 101 10 [1,3,0,6,0,7,0,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70304 : Forces 13 101 10 [1,3,9,6,0,7,0,5,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step70305 : Forces 13 101 10 [1,3,0,6,9,7,0,5,8,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70306 : Forces 13 101 10 [1,3,0,6,0,7,9,5,8,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step70307 : Forces 13 101 10 [1,3,0,6,0,7,0,5,8,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step127899 : Forces 13 101 11 [1,3,0,6,0,7,0,5,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step127900 : Forces 13 101 11 [1,3,10,6,0,7,0,5,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step127901 : Forces 13 101 11 [1,3,0,6,10,7,0,5,8,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step292886 : Forces 13 101 13 [1,3,0,6,0,7,10,5,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292887 : Forces 13 101 13 [1,3,12,6,0,7,10,5,8,0,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292888 : Forces 13 101 13 [1,3,0,6,12,7,10,5,8,0,9,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step292889 : Forces 13 101 13 [1,3,0,6,0,7,10,5,8,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step202359 : Forces 13 101 12 [1,3,0,6,0,7,10,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step292886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292887⟩, True.intro⟩, step292888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127902 : Forces 13 101 11 [1,3,0,6,0,7,10,5,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202359
  decide +kernel

theorem step292890 : Forces 13 101 13 [1,3,0,6,0,7,0,5,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step292891 : Forces 13 101 13 [1,3,12,6,0,7,0,5,8,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292892 : Forces 13 101 13 [1,3,0,6,12,7,0,5,8,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292893 : Forces 13 101 13 [1,3,0,6,0,7,12,5,8,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202360 : Forces 13 101 12 [1,3,0,6,0,7,0,5,8,10,9,2] [] Required := by
  refine splitGap ?_ step292890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292891⟩, True.intro⟩, step292892⟩, True.intro⟩, step292893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127903 : Forces 13 101 11 [1,3,0,6,0,7,0,5,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202360
  decide +kernel

theorem step70308 : Forces 13 101 10 [1,3,0,6,0,7,0,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step127899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127900⟩, True.intro⟩, step127901⟩, True.intro⟩, step127902⟩, True.intro⟩, True.intro⟩, step127903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32808 : Forces 13 101 9 [1,3,0,6,0,7,0,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step70303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70304⟩, True.intro⟩, step70305⟩, True.intro⟩, step70306⟩, True.intro⟩, True.intro⟩, step70307⟩, step70308⟩, True.intro⟩
  decide +kernel

theorem step70309 : Forces 13 101 10 [1,3,0,6,0,7,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70310 : Forces 13 101 10 [1,3,9,6,0,7,0,5,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step70311 : Forces 13 101 10 [1,3,0,6,9,7,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step127904 : Forces 13 101 11 [1,3,0,6,0,7,9,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127905 : Forces 13 101 11 [1,3,10,6,0,7,9,5,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step127906 : Forces 13 101 11 [1,3,0,6,10,7,9,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step127907 : Forces 13 101 11 [1,3,0,6,0,7,9,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step202361 : Forces 13 101 12 [1,3,0,6,0,7,9,5,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step202362 : Forces 13 101 12 [1,3,11,6,0,7,9,5,0,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step202363 : Forces 13 101 12 [1,3,0,6,11,7,9,5,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step202364 : Forces 13 101 12 [1,3,0,6,0,7,9,5,11,8,10,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step127908 : Forces 13 101 11 [1,3,0,6,0,7,9,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step202361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202362⟩, True.intro⟩, step202363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70312 : Forces 13 101 10 [1,3,0,6,0,7,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step127904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127905⟩, True.intro⟩, step127906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127907⟩, True.intro⟩, step127908⟩, True.intro⟩
  decide +kernel

theorem step127909 : Forces 13 101 11 [1,3,0,6,0,7,0,5,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step127910 : Forces 13 101 11 [1,3,10,6,0,7,0,5,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step127911 : Forces 13 101 11 [1,3,0,6,10,7,0,5,9,8,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step127912 : Forces 13 101 11 [1,3,0,6,0,7,10,5,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step202365 : Forces 13 101 12 [1,3,0,6,0,7,0,5,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202366 : Forces 13 101 12 [1,3,11,6,0,7,0,5,9,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step202367 : Forces 13 101 12 [1,3,0,6,11,7,0,5,9,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step202368 : Forces 13 101 12 [1,3,0,6,0,7,11,5,9,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step127913 : Forces 13 101 11 [1,3,0,6,0,7,0,5,9,8,10,2] [] Required := by
  refine splitGap ?_ step202365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202366⟩, True.intro⟩, step202367⟩, True.intro⟩, step202368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70313 : Forces 13 101 10 [1,3,0,6,0,7,0,5,9,8,0,2] [] Required := by
  refine splitGap ?_ step127909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127910⟩, True.intro⟩, step127911⟩, True.intro⟩, step127912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127913⟩, True.intro⟩
  decide +kernel

theorem step127914 : Forces 13 101 11 [1,3,0,6,0,7,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step127915 : Forces 13 101 11 [1,3,10,6,0,7,0,5,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step127916 : Forces 13 101 11 [1,3,0,6,10,7,0,5,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127917 : Forces 13 101 11 [1,3,0,6,0,7,10,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step292894 : Forces 13 101 13 [1,3,0,6,0,7,0,5,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step292895 : Forces 13 101 13 [1,3,12,6,0,7,0,5,10,8,9,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step292896 : Forces 13 101 13 [1,3,0,6,12,7,0,5,10,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292897 : Forces 13 101 13 [1,3,0,6,0,7,12,5,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202369 : Forces 13 101 12 [1,3,0,6,0,7,0,5,10,8,9,2] [] Required := by
  refine splitGap ?_ step292894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292895⟩, True.intro⟩, step292896⟩, True.intro⟩, step292897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127918 : Forces 13 101 11 [1,3,0,6,0,7,0,5,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202369
  decide +kernel

theorem step70314 : Forces 13 101 10 [1,3,0,6,0,7,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step127914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127915⟩, True.intro⟩, step127916⟩, True.intro⟩, step127917⟩, True.intro⟩, step127918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32809 : Forces 13 101 9 [1,3,0,6,0,7,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70310⟩, True.intro⟩, step70311⟩, True.intro⟩, step70312⟩, True.intro⟩, step70313⟩, True.intro⟩, step70314⟩, True.intro⟩
  decide +kernel

theorem step70315 : Forces 13 101 10 [1,3,0,6,0,7,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70316 : Forces 13 101 10 [1,3,9,6,0,7,0,5,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step202370 : Forces 13 101 12 [1,3,0,6,9,7,0,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202371 : Forces 13 101 12 [1,3,11,6,9,7,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step202372 : Forces 13 101 12 [1,3,0,6,9,7,11,5,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step202373 : Forces 13 101 12 [1,3,0,6,9,7,0,5,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step292898 : Forces 13 101 13 [1,3,0,6,9,7,0,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step292899 : Forces 13 101 13 [1,3,12,6,9,7,0,5,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292900 : Forces 13 101 13 [1,3,0,6,9,7,12,5,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step371430 : Forces 13 101 14 [1,3,0,6,9,7,0,5,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371431 : Forces 13 101 14 [1,3,13,6,9,7,0,5,12,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step415306 : Forces 13 101 15 [1,3,0,6,9,7,13,5,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step415307 : Forces 13 101 15 [1,3,14,6,9,7,13,5,12,11,8,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step371432 : Forces 13 101 14 [1,3,0,6,9,7,13,5,12,11,8,2] [] Required := by
  refine splitGap ?_ step415306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292901 : Forces 13 101 13 [1,3,0,6,9,7,0,5,12,11,8,2] [] Required := by
  refine splitGap ?_ step371430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202374 : Forces 13 101 12 [1,3,0,6,9,7,0,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step292898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292900⟩, True.intro⟩, step292901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127919 : Forces 13 101 11 [1,3,0,6,9,7,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202372⟩, True.intro⟩, step202373⟩, step202374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70317 : Forces 13 101 10 [1,3,0,6,9,7,0,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127919
  decide +kernel

theorem step202375 : Forces 13 101 12 [1,3,0,6,0,7,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202376 : Forces 13 101 12 [1,3,11,6,0,7,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292902 : Forces 13 101 13 [1,3,0,6,11,7,9,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292903 : Forces 13 101 13 [1,3,12,6,11,7,9,5,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step292904 : Forces 13 101 13 [1,3,0,6,11,7,9,5,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step371433 : Forces 13 101 14 [1,3,0,6,11,7,9,5,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371434 : Forces 13 101 14 [1,3,13,6,11,7,9,5,0,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371435 : Forces 13 101 14 [1,3,0,6,11,7,9,5,13,12,8,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step292905 : Forces 13 101 13 [1,3,0,6,11,7,9,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step371433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202377 : Forces 13 101 12 [1,3,0,6,11,7,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step292902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292904⟩, step292905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202378 : Forces 13 101 12 [1,3,0,6,0,7,9,5,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202379 : Forces 13 101 12 [1,3,0,6,0,7,9,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step127920 : Forces 13 101 11 [1,3,0,6,0,7,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202376⟩, True.intro⟩, step202377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202378⟩, step202379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70318 : Forces 13 101 10 [1,3,0,6,0,7,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127920
  decide +kernel

theorem step202380 : Forces 13 101 12 [1,3,0,6,0,7,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202381 : Forces 13 101 12 [1,3,11,6,0,7,0,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step292906 : Forces 13 101 13 [1,3,0,6,11,7,0,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step292907 : Forces 13 101 13 [1,3,12,6,11,7,0,5,9,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step292908 : Forces 13 101 13 [1,3,0,6,11,7,12,5,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step371436 : Forces 13 101 14 [1,3,0,6,11,7,0,5,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371437 : Forces 13 101 14 [1,3,13,6,11,7,0,5,9,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371438 : Forces 13 101 14 [1,3,0,6,11,7,13,5,9,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step292909 : Forces 13 101 13 [1,3,0,6,11,7,0,5,9,12,8,2] [] Required := by
  refine splitGap ?_ step371436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202382 : Forces 13 101 12 [1,3,0,6,11,7,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step292906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292908⟩, True.intro⟩, True.intro⟩, step292909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292910 : Forces 13 101 13 [1,3,0,6,0,7,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292911 : Forces 13 101 13 [1,3,12,6,0,7,11,5,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292912 : Forces 13 101 13 [1,3,0,6,12,7,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step292913 : Forces 13 101 13 [1,3,0,6,0,7,11,5,9,12,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step202383 : Forces 13 101 12 [1,3,0,6,0,7,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step292910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292911⟩, True.intro⟩, step292912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292914 : Forces 13 101 13 [1,3,0,6,0,7,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step292915 : Forces 13 101 13 [1,3,12,6,0,7,0,5,9,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step292916 : Forces 13 101 13 [1,3,0,6,12,7,0,5,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292917 : Forces 13 101 13 [1,3,0,6,0,7,12,5,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202384 : Forces 13 101 12 [1,3,0,6,0,7,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step292914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292915⟩, True.intro⟩, step292916⟩, True.intro⟩, step292917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127921 : Forces 13 101 11 [1,3,0,6,0,7,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202381⟩, True.intro⟩, step202382⟩, True.intro⟩, step202383⟩, True.intro⟩, True.intro⟩, step202384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70319 : Forces 13 101 10 [1,3,0,6,0,7,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127921
  decide +kernel

theorem step202385 : Forces 13 101 12 [1,3,0,6,0,7,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202386 : Forces 13 101 12 [1,3,11,6,0,7,0,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step202387 : Forces 13 101 12 [1,3,0,6,11,7,0,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step292918 : Forces 13 101 13 [1,3,0,6,0,7,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step292919 : Forces 13 101 13 [1,3,12,6,0,7,11,5,0,9,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292920 : Forces 13 101 13 [1,3,0,6,12,7,11,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292921 : Forces 13 101 13 [1,3,0,6,0,7,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202388 : Forces 13 101 12 [1,3,0,6,0,7,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step292918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292919⟩, True.intro⟩, step292920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292922 : Forces 13 101 13 [1,3,0,6,0,7,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step292923 : Forces 13 101 13 [1,3,12,6,0,7,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step292924 : Forces 13 101 13 [1,3,0,6,12,7,0,5,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292925 : Forces 13 101 13 [1,3,0,6,0,7,12,5,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202389 : Forces 13 101 12 [1,3,0,6,0,7,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step292922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292923⟩, True.intro⟩, step292924⟩, True.intro⟩, step292925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127922 : Forces 13 101 11 [1,3,0,6,0,7,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202386⟩, True.intro⟩, step202387⟩, True.intro⟩, step202388⟩, True.intro⟩, step202389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70320 : Forces 13 101 10 [1,3,0,6,0,7,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127922
  decide +kernel

theorem step32810 : Forces 13 101 9 [1,3,0,6,0,7,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70316⟩, True.intro⟩, step70317⟩, True.intro⟩, step70318⟩, True.intro⟩, step70319⟩, step70320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14582 : Forces 13 101 8 [1,3,0,6,0,7,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32805⟩, True.intro⟩, step32806⟩, True.intro⟩, step32807⟩, True.intro⟩, step32808⟩, step32809⟩, step32810⟩, True.intro⟩
  decide +kernel

end Pure13L101
