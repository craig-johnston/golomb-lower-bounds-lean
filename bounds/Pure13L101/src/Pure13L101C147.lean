import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24076 : Forces 13 101 9 [1,2,0,0,7,0,0,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step24077 : Forces 13 101 9 [1,2,8,0,7,0,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53904 : Forces 13 101 10 [1,2,0,8,7,0,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step53905 : Forces 13 101 10 [1,2,9,8,7,0,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step170377 : Forces 13 101 12 [1,2,0,8,7,9,0,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170378 : Forces 13 101 12 [1,2,11,8,7,9,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step170379 : Forces 13 101 12 [1,2,0,8,7,9,11,5,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step170380 : Forces 13 101 12 [1,2,0,8,7,9,0,5,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step258010 : Forces 13 101 13 [1,2,0,8,7,9,0,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258011 : Forces 13 101 13 [1,2,12,8,7,9,0,5,0,11,6,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step258012 : Forces 13 101 13 [1,2,0,8,7,9,12,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step258013 : Forces 13 101 13 [1,2,0,8,7,9,0,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170381 : Forces 13 101 12 [1,2,0,8,7,9,0,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step258010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258012⟩, True.intro⟩, step258013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104897 : Forces 13 101 11 [1,2,0,8,7,9,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170379⟩, True.intro⟩, step170380⟩, step170381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53906 : Forces 13 101 10 [1,2,0,8,7,9,0,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104897
  decide +kernel

theorem step170382 : Forces 13 101 12 [1,2,0,8,7,0,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170383 : Forces 13 101 12 [1,2,11,8,7,0,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step258014 : Forces 13 101 13 [1,2,0,8,7,11,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258015 : Forces 13 101 13 [1,2,12,8,7,11,9,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258016 : Forces 13 101 13 [1,2,0,8,7,11,9,5,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258017 : Forces 13 101 13 [1,2,0,8,7,11,9,5,0,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170384 : Forces 13 101 12 [1,2,0,8,7,11,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step258014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258016⟩, step258017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170385 : Forces 13 101 12 [1,2,0,8,7,0,9,5,11,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step258018 : Forces 13 101 13 [1,2,0,8,7,0,9,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258019 : Forces 13 101 13 [1,2,12,8,7,0,9,5,0,11,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258020 : Forces 13 101 13 [1,2,0,8,7,12,9,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step258021 : Forces 13 101 13 [1,2,0,8,7,0,9,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170386 : Forces 13 101 12 [1,2,0,8,7,0,9,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step258018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258019⟩, True.intro⟩, True.intro⟩, step258020⟩, True.intro⟩, True.intro⟩, step258021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104898 : Forces 13 101 11 [1,2,0,8,7,0,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170383⟩, True.intro⟩, True.intro⟩, step170384⟩, True.intro⟩, True.intro⟩, step170385⟩, step170386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53907 : Forces 13 101 10 [1,2,0,8,7,0,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104898
  decide +kernel

theorem step53908 : Forces 13 101 10 [1,2,0,8,7,0,0,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step53909 : Forces 13 101 10 [1,2,0,8,7,0,0,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step24078 : Forces 13 101 9 [1,2,0,8,7,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53905⟩, True.intro⟩, True.intro⟩, step53906⟩, step53907⟩, True.intro⟩, step53908⟩, step53909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53910 : Forces 13 101 10 [1,2,0,0,7,8,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53911 : Forces 13 101 10 [1,2,9,0,7,8,0,5,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step170387 : Forces 13 101 12 [1,2,0,9,7,8,0,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170388 : Forces 13 101 12 [1,2,11,9,7,8,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step170389 : Forces 13 101 12 [1,2,0,9,7,8,11,5,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170390 : Forces 13 101 12 [1,2,0,9,7,8,0,5,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step258022 : Forces 13 101 13 [1,2,0,9,7,8,0,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258023 : Forces 13 101 13 [1,2,12,9,7,8,0,5,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step258024 : Forces 13 101 13 [1,2,0,9,7,8,12,5,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step258025 : Forces 13 101 13 [1,2,0,9,7,8,0,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170391 : Forces 13 101 12 [1,2,0,9,7,8,0,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step258022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258024⟩, True.intro⟩, step258025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104899 : Forces 13 101 11 [1,2,0,9,7,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170389⟩, True.intro⟩, step170390⟩, step170391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53912 : Forces 13 101 10 [1,2,0,9,7,8,0,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104899
  decide +kernel

theorem step170392 : Forces 13 101 12 [1,2,0,0,7,8,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170393 : Forces 13 101 12 [1,2,11,0,7,8,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step258026 : Forces 13 101 13 [1,2,0,11,7,8,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258027 : Forces 13 101 13 [1,2,12,11,7,8,9,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258028 : Forces 13 101 13 [1,2,0,11,7,8,9,5,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258029 : Forces 13 101 13 [1,2,0,11,7,8,9,5,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170394 : Forces 13 101 12 [1,2,0,11,7,8,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step258026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258028⟩, step258029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258030 : Forces 13 101 13 [1,2,0,0,7,8,9,5,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258031 : Forces 13 101 13 [1,2,12,0,7,8,9,5,11,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258032 : Forces 13 101 13 [1,2,0,12,7,8,9,5,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258033 : Forces 13 101 13 [1,2,0,0,7,8,9,5,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170395 : Forces 13 101 12 [1,2,0,0,7,8,9,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step258030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258031⟩, step258032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170396 : Forces 13 101 12 [1,2,0,0,7,8,9,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104900 : Forces 13 101 11 [1,2,0,0,7,8,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170393⟩, step170394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170395⟩, step170396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53913 : Forces 13 101 10 [1,2,0,0,7,8,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104900
  decide +kernel

theorem step170397 : Forces 13 101 12 [1,2,0,0,7,8,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170398 : Forces 13 101 12 [1,2,11,0,7,8,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258034 : Forces 13 101 13 [1,2,0,11,7,8,0,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258035 : Forces 13 101 13 [1,2,12,11,7,8,0,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258036 : Forces 13 101 13 [1,2,0,11,7,8,12,5,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258037 : Forces 13 101 13 [1,2,0,11,7,8,0,5,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170399 : Forces 13 101 12 [1,2,0,11,7,8,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step258034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258036⟩, True.intro⟩, True.intro⟩, step258037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258038 : Forces 13 101 13 [1,2,0,0,7,8,11,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258039 : Forces 13 101 13 [1,2,12,0,7,8,11,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258040 : Forces 13 101 13 [1,2,0,12,7,8,11,5,9,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step258041 : Forces 13 101 13 [1,2,0,0,7,8,11,5,9,12,6,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step170400 : Forces 13 101 12 [1,2,0,0,7,8,11,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step258038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258039⟩, step258040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258042 : Forces 13 101 13 [1,2,0,0,7,8,0,5,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step258043 : Forces 13 101 13 [1,2,12,0,7,8,0,5,9,11,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350846 : Forces 13 101 14 [1,2,0,12,7,8,0,5,9,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350847 : Forces 13 101 14 [1,2,13,12,7,8,0,5,9,11,6,4] [] Required := by
  refine collision 0 5 7 12 35 ?_
  decide +kernel

theorem step350848 : Forces 13 101 14 [1,2,0,12,7,8,13,5,9,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step258044 : Forces 13 101 13 [1,2,0,12,7,8,0,5,9,11,6,4] [] Required := by
  refine splitGap ?_ step350846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258045 : Forces 13 101 13 [1,2,0,0,7,8,12,5,9,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step170401 : Forces 13 101 12 [1,2,0,0,7,8,0,5,9,11,6,4] [] Required := by
  refine splitGap ?_ step258042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258043⟩, step258044⟩, True.intro⟩, True.intro⟩, step258045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104901 : Forces 13 101 11 [1,2,0,0,7,8,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step170397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170398⟩, step170399⟩, True.intro⟩, True.intro⟩, step170400⟩, True.intro⟩, True.intro⟩, step170401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53914 : Forces 13 101 10 [1,2,0,0,7,8,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104901
  decide +kernel

theorem step53915 : Forces 13 101 10 [1,2,0,0,7,8,0,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step24079 : Forces 13 101 9 [1,2,0,0,7,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53911⟩, step53912⟩, True.intro⟩, True.intro⟩, step53913⟩, True.intro⟩, step53914⟩, step53915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53916 : Forces 13 101 10 [1,2,0,0,7,0,8,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53917 : Forces 13 101 10 [1,2,9,0,7,0,8,5,0,0,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2e99294063182108),(3334,p 0xa9294863182108),(3333,p 0x63182108)] ?_
  decide +kernel

theorem step170402 : Forces 13 101 12 [1,2,0,9,7,0,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170403 : Forces 13 101 12 [1,2,11,9,7,0,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step258046 : Forces 13 101 13 [1,2,0,9,7,11,8,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258047 : Forces 13 101 13 [1,2,12,9,7,11,8,5,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step258048 : Forces 13 101 13 [1,2,0,9,7,11,8,5,12,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258049 : Forces 13 101 13 [1,2,0,9,7,11,8,5,0,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170404 : Forces 13 101 12 [1,2,0,9,7,11,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step258046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258048⟩, step258049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170405 : Forces 13 101 12 [1,2,0,9,7,0,8,5,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step258050 : Forces 13 101 13 [1,2,0,9,7,0,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258051 : Forces 13 101 13 [1,2,12,9,7,0,8,5,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step404791 : Forces 13 101 15 [1,2,0,9,7,12,8,5,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404792 : Forces 13 101 15 [1,2,14,9,7,12,8,5,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404793 : Forces 13 101 15 [1,2,0,9,7,12,8,5,14,11,6,4] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step350849 : Forces 13 101 14 [1,2,0,9,7,12,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step404791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258052 : Forces 13 101 13 [1,2,0,9,7,12,8,5,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step350849
  decide +kernel

theorem step258053 : Forces 13 101 13 [1,2,0,9,7,0,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170406 : Forces 13 101 12 [1,2,0,9,7,0,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step258050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258051⟩, True.intro⟩, True.intro⟩, step258052⟩, True.intro⟩, True.intro⟩, step258053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104902 : Forces 13 101 11 [1,2,0,9,7,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170403⟩, True.intro⟩, True.intro⟩, step170404⟩, True.intro⟩, True.intro⟩, step170405⟩, step170406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53918 : Forces 13 101 10 [1,2,0,9,7,0,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104902
  decide +kernel

theorem step170407 : Forces 13 101 12 [1,2,0,0,7,9,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170408 : Forces 13 101 12 [1,2,11,0,7,9,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step258054 : Forces 13 101 13 [1,2,0,11,7,9,8,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258055 : Forces 13 101 13 [1,2,12,11,7,9,8,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step258056 : Forces 13 101 13 [1,2,0,11,7,9,8,5,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258057 : Forces 13 101 13 [1,2,0,11,7,9,8,5,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170409 : Forces 13 101 12 [1,2,0,11,7,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step258054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258056⟩, step258057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170410 : Forces 13 101 12 [1,2,0,0,7,9,8,5,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170411 : Forces 13 101 12 [1,2,0,0,7,9,8,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104903 : Forces 13 101 11 [1,2,0,0,7,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170408⟩, step170409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170410⟩, step170411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53919 : Forces 13 101 10 [1,2,0,0,7,9,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104903
  decide +kernel

theorem step53920 : Forces 13 101 10 [1,2,0,0,7,0,8,5,9,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step170412 : Forces 13 101 12 [1,2,0,0,7,0,8,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170413 : Forces 13 101 12 [1,2,11,0,7,0,8,5,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step258058 : Forces 13 101 13 [1,2,0,11,7,0,8,5,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258059 : Forces 13 101 13 [1,2,12,11,7,0,8,5,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step258060 : Forces 13 101 13 [1,2,0,11,7,12,8,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step258061 : Forces 13 101 13 [1,2,0,11,7,0,8,5,12,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170414 : Forces 13 101 12 [1,2,0,11,7,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step258058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258059⟩, True.intro⟩, True.intro⟩, step258060⟩, True.intro⟩, True.intro⟩, step258061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170415 : Forces 13 101 12 [1,2,0,0,7,11,8,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step170416 : Forces 13 101 12 [1,2,0,0,7,0,8,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104904 : Forces 13 101 11 [1,2,0,0,7,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step170412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170413⟩, step170414⟩, True.intro⟩, step170415⟩, True.intro⟩, True.intro⟩, step170416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53921 : Forces 13 101 10 [1,2,0,0,7,0,8,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104904
  decide +kernel

theorem step24080 : Forces 13 101 9 [1,2,0,0,7,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53917⟩, step53918⟩, True.intro⟩, step53919⟩, True.intro⟩, True.intro⟩, step53920⟩, step53921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53922 : Forces 13 101 10 [1,2,0,0,7,0,0,5,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step53923 : Forces 13 101 10 [1,2,9,0,7,0,0,5,8,0,6,4] [] Required := by
  refine priced 10001 [(455,p 0x19314918a4154c831468a41852082902),(454,p 0x19314916a41344731468a41852082902),(1364,p 0x14a5113463142108),(454,p 0x14a50f3463142108)] ?_
  decide +kernel

theorem step53924 : Forces 13 101 10 [1,2,0,9,7,0,0,5,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170417 : Forces 13 101 12 [1,2,0,0,7,9,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170418 : Forces 13 101 12 [1,2,11,0,7,9,0,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step170419 : Forces 13 101 12 [1,2,0,11,7,9,0,5,8,0,6,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step170420 : Forces 13 101 12 [1,2,0,0,7,9,11,5,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step170421 : Forces 13 101 12 [1,2,0,0,7,9,0,5,8,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step104905 : Forces 13 101 11 [1,2,0,0,7,9,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170418⟩, step170419⟩, True.intro⟩, True.intro⟩, step170420⟩, True.intro⟩, True.intro⟩, step170421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53925 : Forces 13 101 10 [1,2,0,0,7,9,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104905
  decide +kernel

theorem step53926 : Forces 13 101 10 [1,2,0,0,7,0,9,5,8,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step53927 : Forces 13 101 10 [1,2,0,0,7,0,0,5,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24081 : Forces 13 101 9 [1,2,0,0,7,0,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step53922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53923⟩, step53924⟩, True.intro⟩, step53925⟩, step53926⟩, True.intro⟩, True.intro⟩, step53927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53928 : Forces 13 101 10 [1,2,0,0,7,0,0,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step53929 : Forces 13 101 10 [1,2,9,0,7,0,0,5,0,8,6,4] [] Required := by
  refine priced 10000 [(303,p 0xc98941344731468a41852082902),(909,p 0x264a5044d18c5162106),(909,p 0x99294113463142108),(909,p 0x1294913463142108),(2728,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step170422 : Forces 13 101 12 [1,2,0,9,7,0,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step170423 : Forces 13 101 12 [1,2,11,9,7,0,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170424 : Forces 13 101 12 [1,2,0,9,7,11,0,5,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step170425 : Forces 13 101 12 [1,2,0,9,7,0,11,5,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170426 : Forces 13 101 12 [1,2,0,9,7,0,0,5,11,8,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104906 : Forces 13 101 11 [1,2,0,9,7,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170423⟩, True.intro⟩, True.intro⟩, step170424⟩, step170425⟩, True.intro⟩, step170426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53930 : Forces 13 101 10 [1,2,0,9,7,0,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104906
  decide +kernel

theorem step170427 : Forces 13 101 12 [1,2,0,0,7,9,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step170428 : Forces 13 101 12 [1,2,11,0,7,9,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170429 : Forces 13 101 12 [1,2,0,11,7,9,0,5,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step170430 : Forces 13 101 12 [1,2,0,0,7,9,11,5,0,8,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step170431 : Forces 13 101 12 [1,2,0,0,7,9,0,5,11,8,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step104907 : Forces 13 101 11 [1,2,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170428⟩, step170429⟩, True.intro⟩, True.intro⟩, step170430⟩, True.intro⟩, step170431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53931 : Forces 13 101 10 [1,2,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104907
  decide +kernel

theorem step53932 : Forces 13 101 10 [1,2,0,0,7,0,9,5,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53933 : Forces 13 101 10 [1,2,0,0,7,0,0,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24082 : Forces 13 101 9 [1,2,0,0,7,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step53928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53929⟩, step53930⟩, True.intro⟩, step53931⟩, step53932⟩, True.intro⟩, step53933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10936 : Forces 13 101 8 [1,2,0,0,7,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step24076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24077⟩, step24078⟩, True.intro⟩, step24079⟩, step24080⟩, True.intro⟩, step24081⟩, step24082⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
