import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24069 : Forces 13 101 9 [1,2,0,7,0,0,0,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step24070 : Forces 13 101 9 [1,2,8,7,0,0,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53874 : Forces 13 101 10 [1,2,0,7,8,0,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step53875 : Forces 13 101 10 [1,2,9,7,8,0,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step170307 : Forces 13 101 12 [1,2,0,7,8,9,0,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170308 : Forces 13 101 12 [1,2,11,7,8,9,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step170309 : Forces 13 101 12 [1,2,0,7,8,9,11,5,0,0,6,4] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step170310 : Forces 13 101 12 [1,2,0,7,8,9,0,5,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step170311 : Forces 13 101 12 [1,2,0,7,8,9,0,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104883 : Forces 13 101 11 [1,2,0,7,8,9,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170309⟩, True.intro⟩, step170310⟩, step170311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53876 : Forces 13 101 10 [1,2,0,7,8,9,0,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104883
  decide +kernel

theorem step170312 : Forces 13 101 12 [1,2,0,7,8,0,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170313 : Forces 13 101 12 [1,2,11,7,8,0,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step257942 : Forces 13 101 13 [1,2,0,7,8,11,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257943 : Forces 13 101 13 [1,2,12,7,8,11,9,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257944 : Forces 13 101 13 [1,2,0,7,8,11,9,5,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step350835 : Forces 13 101 14 [1,2,0,7,8,11,9,5,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350836 : Forces 13 101 14 [1,2,13,7,8,11,9,5,0,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350837 : Forces 13 101 14 [1,2,0,7,8,11,9,5,13,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step257945 : Forces 13 101 13 [1,2,0,7,8,11,9,5,0,12,6,4] [] Required := by
  refine splitGap ?_ step350835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170314 : Forces 13 101 12 [1,2,0,7,8,11,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step257942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257944⟩, step257945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170315 : Forces 13 101 12 [1,2,0,7,8,0,9,5,11,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step257946 : Forces 13 101 13 [1,2,0,7,8,0,9,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257947 : Forces 13 101 13 [1,2,12,7,8,0,9,5,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257948 : Forces 13 101 13 [1,2,0,7,8,12,9,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step257949 : Forces 13 101 13 [1,2,0,7,8,0,9,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170316 : Forces 13 101 12 [1,2,0,7,8,0,9,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step257946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257947⟩, True.intro⟩, True.intro⟩, step257948⟩, True.intro⟩, True.intro⟩, step257949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104884 : Forces 13 101 11 [1,2,0,7,8,0,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170313⟩, True.intro⟩, True.intro⟩, step170314⟩, True.intro⟩, True.intro⟩, step170315⟩, step170316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53877 : Forces 13 101 10 [1,2,0,7,8,0,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104884
  decide +kernel

theorem step53878 : Forces 13 101 10 [1,2,0,7,8,0,0,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step53879 : Forces 13 101 10 [1,2,0,7,8,0,0,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step24071 : Forces 13 101 9 [1,2,0,7,8,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53875⟩, True.intro⟩, True.intro⟩, step53876⟩, step53877⟩, True.intro⟩, step53878⟩, step53879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53880 : Forces 13 101 10 [1,2,0,7,0,8,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53881 : Forces 13 101 10 [1,2,9,7,0,8,0,5,0,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step170317 : Forces 13 101 12 [1,2,0,7,9,8,0,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170318 : Forces 13 101 12 [1,2,11,7,9,8,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step170319 : Forces 13 101 12 [1,2,0,7,9,8,11,5,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170320 : Forces 13 101 12 [1,2,0,7,9,8,0,5,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step170321 : Forces 13 101 12 [1,2,0,7,9,8,0,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104885 : Forces 13 101 11 [1,2,0,7,9,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170319⟩, True.intro⟩, step170320⟩, step170321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53882 : Forces 13 101 10 [1,2,0,7,9,8,0,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104885
  decide +kernel

theorem step170322 : Forces 13 101 12 [1,2,0,7,0,8,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170323 : Forces 13 101 12 [1,2,11,7,0,8,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step257950 : Forces 13 101 13 [1,2,0,7,11,8,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257951 : Forces 13 101 13 [1,2,12,7,11,8,9,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257952 : Forces 13 101 13 [1,2,0,7,11,8,9,5,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step257953 : Forces 13 101 13 [1,2,0,7,11,8,9,5,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170324 : Forces 13 101 12 [1,2,0,7,11,8,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step257950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257952⟩, step257953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257954 : Forces 13 101 13 [1,2,0,7,0,8,9,5,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257955 : Forces 13 101 13 [1,2,12,7,0,8,9,5,11,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257956 : Forces 13 101 13 [1,2,0,7,12,8,9,5,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257957 : Forces 13 101 13 [1,2,0,7,0,8,9,5,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170325 : Forces 13 101 12 [1,2,0,7,0,8,9,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step257954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257955⟩, True.intro⟩, step257956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170326 : Forces 13 101 12 [1,2,0,7,0,8,9,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104886 : Forces 13 101 11 [1,2,0,7,0,8,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170323⟩, True.intro⟩, step170324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170325⟩, step170326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53883 : Forces 13 101 10 [1,2,0,7,0,8,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104886
  decide +kernel

theorem step170327 : Forces 13 101 12 [1,2,0,7,0,8,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170328 : Forces 13 101 12 [1,2,11,7,0,8,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step257958 : Forces 13 101 13 [1,2,0,7,11,8,0,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257959 : Forces 13 101 13 [1,2,12,7,11,8,0,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step257960 : Forces 13 101 13 [1,2,0,7,11,8,12,5,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257961 : Forces 13 101 13 [1,2,0,7,11,8,0,5,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170329 : Forces 13 101 12 [1,2,0,7,11,8,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step257958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257960⟩, True.intro⟩, True.intro⟩, step257961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257962 : Forces 13 101 13 [1,2,0,7,0,8,11,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257963 : Forces 13 101 13 [1,2,12,7,0,8,11,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step257964 : Forces 13 101 13 [1,2,0,7,12,8,11,5,9,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step257965 : Forces 13 101 13 [1,2,0,7,0,8,11,5,9,12,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step170330 : Forces 13 101 12 [1,2,0,7,0,8,11,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step257962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257963⟩, True.intro⟩, step257964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170331 : Forces 13 101 12 [1,2,0,7,0,8,0,5,9,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104887 : Forces 13 101 11 [1,2,0,7,0,8,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step170327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170328⟩, True.intro⟩, step170329⟩, True.intro⟩, step170330⟩, True.intro⟩, True.intro⟩, step170331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53884 : Forces 13 101 10 [1,2,0,7,0,8,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104887
  decide +kernel

theorem step170332 : Forces 13 101 12 [1,2,0,7,0,8,0,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170333 : Forces 13 101 12 [1,2,11,7,0,8,0,5,0,9,6,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step170334 : Forces 13 101 12 [1,2,0,7,11,8,0,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170335 : Forces 13 101 12 [1,2,0,7,0,8,11,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step170336 : Forces 13 101 12 [1,2,0,7,0,8,0,5,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104888 : Forces 13 101 11 [1,2,0,7,0,8,0,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step170332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170333⟩, True.intro⟩, step170334⟩, True.intro⟩, step170335⟩, True.intro⟩, step170336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53885 : Forces 13 101 10 [1,2,0,7,0,8,0,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104888
  decide +kernel

theorem step24072 : Forces 13 101 9 [1,2,0,7,0,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53881⟩, True.intro⟩, step53882⟩, True.intro⟩, step53883⟩, True.intro⟩, step53884⟩, step53885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53886 : Forces 13 101 10 [1,2,0,7,0,0,8,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53887 : Forces 13 101 10 [1,2,9,7,0,0,8,5,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step170337 : Forces 13 101 12 [1,2,0,7,9,0,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170338 : Forces 13 101 12 [1,2,11,7,9,0,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257966 : Forces 13 101 13 [1,2,0,7,9,11,8,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257967 : Forces 13 101 13 [1,2,12,7,9,11,8,5,0,0,6,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step257968 : Forces 13 101 13 [1,2,0,7,9,11,8,5,12,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step404785 : Forces 13 101 15 [1,2,0,7,9,11,8,5,0,12,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404786 : Forces 13 101 15 [1,2,14,7,9,11,8,5,0,12,6,4] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step404787 : Forces 13 101 15 [1,2,0,7,9,11,8,5,14,12,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step350838 : Forces 13 101 14 [1,2,0,7,9,11,8,5,0,12,6,4] [] Required := by
  refine splitGap ?_ step404785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257969 : Forces 13 101 13 [1,2,0,7,9,11,8,5,0,12,6,4] [] Required := by
  refine advance 6 8 ?_ step350838
  decide +kernel

theorem step170339 : Forces 13 101 12 [1,2,0,7,9,11,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step257966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257968⟩, step257969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170340 : Forces 13 101 12 [1,2,0,7,9,0,8,5,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step257970 : Forces 13 101 13 [1,2,0,7,9,0,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257971 : Forces 13 101 13 [1,2,12,7,9,0,8,5,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257972 : Forces 13 101 13 [1,2,0,7,9,12,8,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257973 : Forces 13 101 13 [1,2,0,7,9,0,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170341 : Forces 13 101 12 [1,2,0,7,9,0,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step257970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257971⟩, True.intro⟩, True.intro⟩, step257972⟩, True.intro⟩, True.intro⟩, step257973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104889 : Forces 13 101 11 [1,2,0,7,9,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170338⟩, True.intro⟩, True.intro⟩, step170339⟩, True.intro⟩, True.intro⟩, step170340⟩, step170341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53888 : Forces 13 101 10 [1,2,0,7,9,0,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104889
  decide +kernel

theorem step170342 : Forces 13 101 12 [1,2,0,7,0,9,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170343 : Forces 13 101 12 [1,2,11,7,0,9,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257974 : Forces 13 101 13 [1,2,0,7,11,9,8,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257975 : Forces 13 101 13 [1,2,12,7,11,9,8,5,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step257976 : Forces 13 101 13 [1,2,0,7,11,9,8,5,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step257977 : Forces 13 101 13 [1,2,0,7,11,9,8,5,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170344 : Forces 13 101 12 [1,2,0,7,11,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step257974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257976⟩, step257977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257978 : Forces 13 101 13 [1,2,0,7,0,9,8,5,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257979 : Forces 13 101 13 [1,2,12,7,0,9,8,5,11,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step257980 : Forces 13 101 13 [1,2,0,7,12,9,8,5,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257981 : Forces 13 101 13 [1,2,0,7,0,9,8,5,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170345 : Forces 13 101 12 [1,2,0,7,0,9,8,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step257978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257979⟩, True.intro⟩, step257980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170346 : Forces 13 101 12 [1,2,0,7,0,9,8,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104890 : Forces 13 101 11 [1,2,0,7,0,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170343⟩, True.intro⟩, step170344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170345⟩, step170346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53889 : Forces 13 101 10 [1,2,0,7,0,9,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104890
  decide +kernel

theorem step170347 : Forces 13 101 12 [1,2,0,7,0,0,8,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170348 : Forces 13 101 12 [1,2,11,7,0,0,8,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step170349 : Forces 13 101 12 [1,2,0,7,11,0,8,5,9,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step257982 : Forces 13 101 13 [1,2,0,7,0,11,8,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257983 : Forces 13 101 13 [1,2,12,7,0,11,8,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step257984 : Forces 13 101 13 [1,2,0,7,12,11,8,5,9,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step257985 : Forces 13 101 13 [1,2,0,7,0,11,8,5,9,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170350 : Forces 13 101 12 [1,2,0,7,0,11,8,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step257982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257983⟩, True.intro⟩, step257984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170351 : Forces 13 101 12 [1,2,0,7,0,0,8,5,9,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104891 : Forces 13 101 11 [1,2,0,7,0,0,8,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step170347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170348⟩, True.intro⟩, step170349⟩, step170350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53890 : Forces 13 101 10 [1,2,0,7,0,0,8,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104891
  decide +kernel

theorem step170352 : Forces 13 101 12 [1,2,0,7,0,0,8,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170353 : Forces 13 101 12 [1,2,11,7,0,0,8,5,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257986 : Forces 13 101 13 [1,2,0,7,11,0,8,5,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257987 : Forces 13 101 13 [1,2,12,7,11,0,8,5,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404788 : Forces 13 101 15 [1,2,0,7,11,12,8,5,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404789 : Forces 13 101 15 [1,2,14,7,11,12,8,5,0,9,6,4] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step404790 : Forces 13 101 15 [1,2,0,7,11,12,8,5,14,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step350839 : Forces 13 101 14 [1,2,0,7,11,12,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step404788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257988 : Forces 13 101 13 [1,2,0,7,11,12,8,5,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step350839
  decide +kernel

theorem step257989 : Forces 13 101 13 [1,2,0,7,11,0,8,5,12,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170354 : Forces 13 101 12 [1,2,0,7,11,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step257986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257987⟩, True.intro⟩, True.intro⟩, step257988⟩, True.intro⟩, True.intro⟩, step257989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170355 : Forces 13 101 12 [1,2,0,7,0,11,8,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step170356 : Forces 13 101 12 [1,2,0,7,0,0,8,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104892 : Forces 13 101 11 [1,2,0,7,0,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step170352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170353⟩, True.intro⟩, step170354⟩, step170355⟩, True.intro⟩, True.intro⟩, step170356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53891 : Forces 13 101 10 [1,2,0,7,0,0,8,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104892
  decide +kernel

theorem step24073 : Forces 13 101 9 [1,2,0,7,0,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53887⟩, True.intro⟩, step53888⟩, step53889⟩, True.intro⟩, True.intro⟩, step53890⟩, step53891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53892 : Forces 13 101 10 [1,2,0,7,0,0,0,5,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step53893 : Forces 13 101 10 [1,2,9,7,0,0,0,5,8,0,6,4] [] Required := by
  refine priced 9999 [(251,p 0x19314918a4154d118a40c51862882942),(171,p 0x19314918a4134d118a40c51862882942),(251,p 0x19314914a41344f14a40a51852882942),(164,p 0x64c5249a278a520528c2944),(178,p 0x1929492689e2948),(105,p 0x1929492289a2948),(171,p 0x64a5248a2314a),(181,p 0x64a52489e314a),(105,p 0xc52889e314a),(177,p 0xb52889e314a),(321,p 0x79a294a)] ?_
  decide +kernel

theorem step53894 : Forces 13 101 10 [1,2,0,7,9,0,0,5,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170357 : Forces 13 101 12 [1,2,0,7,0,9,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170358 : Forces 13 101 12 [1,2,11,7,0,9,0,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step257990 : Forces 13 101 13 [1,2,0,7,11,9,0,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257991 : Forces 13 101 13 [1,2,12,7,11,9,0,5,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257992 : Forces 13 101 13 [1,2,0,7,11,9,12,5,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257993 : Forces 13 101 13 [1,2,0,7,11,9,0,5,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170359 : Forces 13 101 12 [1,2,0,7,11,9,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step257990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257992⟩, True.intro⟩, True.intro⟩, step257993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257994 : Forces 13 101 13 [1,2,0,7,0,9,11,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257995 : Forces 13 101 13 [1,2,12,7,0,9,11,5,8,0,6,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step257996 : Forces 13 101 13 [1,2,0,7,12,9,11,5,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257997 : Forces 13 101 13 [1,2,0,7,0,9,11,5,8,12,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step170360 : Forces 13 101 12 [1,2,0,7,0,9,11,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step257994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257995⟩, True.intro⟩, step257996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170361 : Forces 13 101 12 [1,2,0,7,0,9,0,5,8,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104893 : Forces 13 101 11 [1,2,0,7,0,9,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170358⟩, True.intro⟩, step170359⟩, True.intro⟩, step170360⟩, True.intro⟩, True.intro⟩, step170361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53895 : Forces 13 101 10 [1,2,0,7,0,9,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104893
  decide +kernel

theorem step170362 : Forces 13 101 12 [1,2,0,7,0,0,9,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170363 : Forces 13 101 12 [1,2,11,7,0,0,9,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step170364 : Forces 13 101 12 [1,2,0,7,11,0,9,5,8,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step257998 : Forces 13 101 13 [1,2,0,7,0,11,9,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257999 : Forces 13 101 13 [1,2,12,7,0,11,9,5,8,0,6,4] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step258000 : Forces 13 101 13 [1,2,0,7,12,11,9,5,8,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step258001 : Forces 13 101 13 [1,2,0,7,0,11,9,5,8,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170365 : Forces 13 101 12 [1,2,0,7,0,11,9,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step257998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257999⟩, True.intro⟩, step258000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170366 : Forces 13 101 12 [1,2,0,7,0,0,9,5,8,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104894 : Forces 13 101 11 [1,2,0,7,0,0,9,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170363⟩, True.intro⟩, step170364⟩, step170365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53896 : Forces 13 101 10 [1,2,0,7,0,0,9,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104894
  decide +kernel

theorem step53897 : Forces 13 101 10 [1,2,0,7,0,0,0,5,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24074 : Forces 13 101 9 [1,2,0,7,0,0,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step53892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53893⟩, True.intro⟩, step53894⟩, step53895⟩, step53896⟩, True.intro⟩, True.intro⟩, step53897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53898 : Forces 13 101 10 [1,2,0,7,0,0,0,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step53899 : Forces 13 101 10 [1,2,9,7,0,0,0,5,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step170367 : Forces 13 101 12 [1,2,0,7,9,0,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step170368 : Forces 13 101 12 [1,2,11,7,9,0,0,5,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step258002 : Forces 13 101 13 [1,2,0,7,9,11,0,5,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258003 : Forces 13 101 13 [1,2,12,7,9,11,0,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350840 : Forces 13 101 14 [1,2,0,7,9,11,12,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350841 : Forces 13 101 14 [1,2,13,7,9,11,12,5,0,8,6,4] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step350842 : Forces 13 101 14 [1,2,0,7,9,11,12,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step258004 : Forces 13 101 13 [1,2,0,7,9,11,12,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step350840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258005 : Forces 13 101 13 [1,2,0,7,9,11,0,5,12,8,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step170369 : Forces 13 101 12 [1,2,0,7,9,11,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step258002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258004⟩, True.intro⟩, step258005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170370 : Forces 13 101 12 [1,2,0,7,9,0,11,5,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170371 : Forces 13 101 12 [1,2,0,7,9,0,0,5,11,8,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104895 : Forces 13 101 11 [1,2,0,7,9,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170368⟩, True.intro⟩, True.intro⟩, step170369⟩, step170370⟩, True.intro⟩, step170371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53900 : Forces 13 101 10 [1,2,0,7,9,0,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104895
  decide +kernel

theorem step170372 : Forces 13 101 12 [1,2,0,7,0,9,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170373 : Forces 13 101 12 [1,2,11,7,0,9,0,5,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step170374 : Forces 13 101 12 [1,2,0,7,11,9,0,5,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step258006 : Forces 13 101 13 [1,2,0,7,0,9,11,5,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258007 : Forces 13 101 13 [1,2,12,7,0,9,11,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350843 : Forces 13 101 14 [1,2,0,7,12,9,11,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350844 : Forces 13 101 14 [1,2,13,7,12,9,11,5,0,8,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350845 : Forces 13 101 14 [1,2,0,7,12,9,11,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step258008 : Forces 13 101 13 [1,2,0,7,12,9,11,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step350843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258009 : Forces 13 101 13 [1,2,0,7,0,9,11,5,12,8,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step170375 : Forces 13 101 12 [1,2,0,7,0,9,11,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step258006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258007⟩, True.intro⟩, step258008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170376 : Forces 13 101 12 [1,2,0,7,0,9,0,5,11,8,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104896 : Forces 13 101 11 [1,2,0,7,0,9,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170373⟩, True.intro⟩, step170374⟩, True.intro⟩, step170375⟩, True.intro⟩, step170376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53901 : Forces 13 101 10 [1,2,0,7,0,9,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104896
  decide +kernel

theorem step53902 : Forces 13 101 10 [1,2,0,7,0,0,9,5,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53903 : Forces 13 101 10 [1,2,0,7,0,0,0,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24075 : Forces 13 101 9 [1,2,0,7,0,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step53898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53899⟩, True.intro⟩, step53900⟩, step53901⟩, step53902⟩, True.intro⟩, step53903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10935 : Forces 13 101 8 [1,2,0,7,0,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step24069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24070⟩, True.intro⟩, step24071⟩, step24072⟩, step24073⟩, True.intro⟩, step24074⟩, step24075⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
