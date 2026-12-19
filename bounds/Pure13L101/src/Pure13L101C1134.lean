import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135664 : Forces 13 101 11 [1,4,0,0,3,0,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step135665 : Forces 13 101 11 [1,4,10,0,3,0,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step212351 : Forces 13 101 12 [1,4,0,10,3,0,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step212352 : Forces 13 101 12 [1,4,11,10,3,0,0,8,6,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x32629229482689062863103186),(715,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step212353 : Forces 13 101 12 [1,4,0,10,3,11,0,8,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step305014 : Forces 13 101 13 [1,4,0,10,3,0,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305015 : Forces 13 101 13 [1,4,12,10,3,0,11,8,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step305016 : Forces 13 101 13 [1,4,0,10,3,12,11,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step305017 : Forces 13 101 13 [1,4,0,10,3,0,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step212354 : Forces 13 101 12 [1,4,0,10,3,0,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step305014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305015⟩, True.intro⟩, True.intro⟩, step305016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212355 : Forces 13 101 12 [1,4,0,10,3,0,0,8,6,11,7,2] [] Required := by
  refine priced 10000 [(741,p 0x154c831439882c518828c2),(370,p 0x1344831431882c518828c2)] ?_
  decide +kernel

theorem step135666 : Forces 13 101 11 [1,4,0,10,3,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step212351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212352⟩, True.intro⟩, True.intro⟩, step212353⟩, step212354⟩, True.intro⟩, True.intro⟩, step212355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212356 : Forces 13 101 12 [1,4,0,0,3,10,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step305018 : Forces 13 101 13 [1,4,11,0,3,10,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step305019 : Forces 13 101 13 [1,4,11,12,3,10,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step449940 : Forces 13 101 18 [1,4,11,0,3,10,12,8,6,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449941 : Forces 13 101 18 [1,4,11,17,3,10,12,8,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step449942 : Forces 13 101 18 [1,4,11,0,3,10,12,8,6,17,7,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step446785 : Forces 13 101 17 [1,4,11,0,3,10,12,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step449940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438714 : Forces 13 101 16 [1,4,11,0,3,10,12,8,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step446785
  decide +kernel

theorem step418813 : Forces 13 101 15 [1,4,11,0,3,10,12,8,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step438714
  decide +kernel

theorem step378035 : Forces 13 101 14 [1,4,11,0,3,10,12,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step418813
  decide +kernel

theorem step305020 : Forces 13 101 13 [1,4,11,0,3,10,12,8,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step378035
  decide +kernel

theorem step305021 : Forces 13 101 13 [1,4,11,0,3,10,0,8,6,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step212357 : Forces 13 101 12 [1,4,11,0,3,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step305018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305019⟩, True.intro⟩, True.intro⟩, step305020⟩, True.intro⟩, True.intro⟩, step305021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212358 : Forces 13 101 12 [1,4,0,11,3,10,0,8,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step305022 : Forces 13 101 13 [1,4,0,0,3,10,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step438715 : Forces 13 101 16 [1,4,12,0,3,10,11,8,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438716 : Forces 13 101 16 [1,4,12,15,3,10,11,8,6,0,7,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step438717 : Forces 13 101 16 [1,4,12,0,3,10,11,8,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step418814 : Forces 13 101 15 [1,4,12,0,3,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step438715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378036 : Forces 13 101 14 [1,4,12,0,3,10,11,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step418814
  decide +kernel

theorem step305023 : Forces 13 101 13 [1,4,12,0,3,10,11,8,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step378036
  decide +kernel

theorem step305024 : Forces 13 101 13 [1,4,0,12,3,10,11,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step305025 : Forces 13 101 13 [1,4,0,0,3,10,11,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step212359 : Forces 13 101 12 [1,4,0,0,3,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step305022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305023⟩, step305024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305026 : Forces 13 101 13 [1,4,0,0,3,10,0,8,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step305027 : Forces 13 101 13 [1,4,12,0,3,10,0,8,6,11,7,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step305028 : Forces 13 101 13 [1,4,0,12,3,10,0,8,6,11,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step305029 : Forces 13 101 13 [1,4,0,0,3,10,12,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212360 : Forces 13 101 12 [1,4,0,0,3,10,0,8,6,11,7,2] [] Required := by
  refine splitGap ?_ step305026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305027⟩, step305028⟩, True.intro⟩, True.intro⟩, step305029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135667 : Forces 13 101 11 [1,4,0,0,3,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step212356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212357⟩, step212358⟩, True.intro⟩, True.intro⟩, step212359⟩, True.intro⟩, True.intro⟩, step212360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212361 : Forces 13 101 12 [1,4,0,0,3,0,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step305030 : Forces 13 101 13 [1,4,11,0,3,0,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305031 : Forces 13 101 13 [1,4,11,12,3,0,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step305032 : Forces 13 101 13 [1,4,11,0,3,12,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step305033 : Forces 13 101 13 [1,4,11,0,3,0,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212362 : Forces 13 101 12 [1,4,11,0,3,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step305030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305031⟩, True.intro⟩, step305032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212363 : Forces 13 101 12 [1,4,0,11,3,0,10,8,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step212364 : Forces 13 101 12 [1,4,0,0,3,11,10,8,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step212365 : Forces 13 101 12 [1,4,0,0,3,0,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step135668 : Forces 13 101 11 [1,4,0,0,3,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step212361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212362⟩, step212363⟩, True.intro⟩, step212364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212366 : Forces 13 101 12 [1,4,0,0,3,0,0,8,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step212367 : Forces 13 101 12 [1,4,11,0,3,0,0,8,6,10,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step212368 : Forces 13 101 12 [1,4,0,11,3,0,0,8,6,10,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step212369 : Forces 13 101 12 [1,4,0,0,3,11,0,8,6,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step212370 : Forces 13 101 12 [1,4,0,0,3,0,11,8,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step135669 : Forces 13 101 11 [1,4,0,0,3,0,0,8,6,10,7,2] [] Required := by
  refine splitGap ?_ step212366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212367⟩, step212368⟩, True.intro⟩, step212369⟩, step212370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75709 : Forces 13 101 10 [1,4,0,0,3,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step135664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135665⟩, step135666⟩, True.intro⟩, step135667⟩, step135668⟩, True.intro⟩, True.intro⟩, step135669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35620 : Forces 13 101 9 [1,4,0,0,3,0,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75709
  decide +kernel

theorem step135670 : Forces 13 101 11 [1,4,0,0,3,0,0,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step135671 : Forces 13 101 11 [1,4,10,0,3,0,0,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step212371 : Forces 13 101 12 [1,4,0,10,3,0,0,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step212372 : Forces 13 101 12 [1,4,11,10,3,0,0,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212373 : Forces 13 101 12 [1,4,0,10,3,11,0,0,6,8,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step305034 : Forces 13 101 13 [1,4,0,10,3,0,11,0,6,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305035 : Forces 13 101 13 [1,4,12,10,3,0,11,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305036 : Forces 13 101 13 [1,4,0,10,3,12,11,0,6,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305037 : Forces 13 101 13 [1,4,0,10,3,0,11,12,6,8,7,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step212374 : Forces 13 101 12 [1,4,0,10,3,0,11,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step305034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305035⟩, True.intro⟩, True.intro⟩, step305036⟩, True.intro⟩, step305037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212375 : Forces 13 101 12 [1,4,0,10,3,0,0,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135672 : Forces 13 101 11 [1,4,0,10,3,0,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step212371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212372⟩, True.intro⟩, True.intro⟩, step212373⟩, step212374⟩, step212375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135673 : Forces 13 101 11 [1,4,0,0,3,10,0,0,6,8,7,2] [] Required := by
  refine priced 10000 [(2000,p 0x4d11ce60e728d1c318818c2),(1333,p 0x98e738b1c318818c2),(667,p 0x4c739c2908)] ?_
  decide +kernel

theorem step212376 : Forces 13 101 12 [1,4,0,0,3,0,10,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212377 : Forces 13 101 12 [1,4,11,0,3,0,10,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212378 : Forces 13 101 12 [1,4,0,11,3,0,10,0,6,8,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step212379 : Forces 13 101 12 [1,4,0,0,3,11,10,0,6,8,7,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step212380 : Forces 13 101 12 [1,4,0,0,3,0,10,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135674 : Forces 13 101 11 [1,4,0,0,3,0,10,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step212376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212377⟩, step212378⟩, True.intro⟩, step212379⟩, True.intro⟩, step212380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135675 : Forces 13 101 11 [1,4,0,0,3,0,0,10,6,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step75710 : Forces 13 101 10 [1,4,0,0,3,0,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step135670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135671⟩, step135672⟩, True.intro⟩, step135673⟩, step135674⟩, step135675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35621 : Forces 13 101 9 [1,4,0,0,3,0,0,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step75710
  decide +kernel

theorem step15872 : Forces 13 101 8 [1,4,0,0,3,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step35622 : Forces 13 101 9 [1,4,7,0,3,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step35623 : Forces 13 101 9 [1,4,7,8,3,0,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step35624 : Forces 13 101 9 [1,4,7,0,3,8,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step75711 : Forces 13 101 10 [1,4,7,0,3,0,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75712 : Forces 13 101 10 [1,4,7,9,3,0,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75713 : Forces 13 101 10 [1,4,7,0,3,9,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135676 : Forces 13 101 11 [1,4,7,0,3,0,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135677 : Forces 13 101 11 [1,4,7,10,3,0,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step418815 : Forces 13 101 15 [1,4,7,0,3,10,8,9,0,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step418816 : Forces 13 101 15 [1,4,7,14,3,10,8,9,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418817 : Forces 13 101 15 [1,4,7,0,3,10,8,9,14,6,0,2] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b40c59c88e41872083902)] ?_
  decide +kernel

theorem step438718 : Forces 13 101 16 [1,4,7,0,3,10,8,9,0,6,14,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step438719 : Forces 13 101 16 [1,4,7,15,3,10,8,9,0,6,14,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step438720 : Forces 13 101 16 [1,4,7,0,3,10,8,9,15,6,14,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step418818 : Forces 13 101 15 [1,4,7,0,3,10,8,9,0,6,14,2] [] Required := by
  refine splitGap ?_ step438718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378037 : Forces 13 101 14 [1,4,7,0,3,10,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step418815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418817⟩, True.intro⟩, step418818⟩, True.intro⟩
  decide +kernel

theorem step305038 : Forces 13 101 13 [1,4,7,0,3,10,8,9,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step378037
  decide +kernel

theorem step212381 : Forces 13 101 12 [1,4,7,0,3,10,8,9,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step305038
  decide +kernel

theorem step135678 : Forces 13 101 11 [1,4,7,0,3,10,8,9,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step212381
  decide +kernel

theorem step135679 : Forces 13 101 11 [1,4,7,0,3,0,8,9,10,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135680 : Forces 13 101 11 [1,4,7,0,3,0,8,9,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75714 : Forces 13 101 10 [1,4,7,0,3,0,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step135676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135677⟩, True.intro⟩, step135678⟩, True.intro⟩, True.intro⟩, step135679⟩, True.intro⟩, step135680⟩, True.intro⟩
  decide +kernel

theorem step135681 : Forces 13 101 11 [1,4,7,0,3,0,8,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135682 : Forces 13 101 11 [1,4,7,10,3,0,8,0,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135683 : Forces 13 101 11 [1,4,7,0,3,10,8,0,9,6,0,2] [] Required := by
  refine priced 80 [(1,p 0x19316a18b499290714830a41478e41862083102),(6,p 0x19316a18b495290710830841478c41852082902),(18,p 0xc5ac4210)] ?_
  decide +kernel

theorem step135684 : Forces 13 101 11 [1,4,7,0,3,0,8,10,9,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135685 : Forces 13 101 11 [1,4,7,0,3,0,8,0,9,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75715 : Forces 13 101 10 [1,4,7,0,3,0,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step135681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135682⟩, True.intro⟩, step135683⟩, True.intro⟩, step135684⟩, True.intro⟩, True.intro⟩, step135685⟩, True.intro⟩
  decide +kernel

theorem step75716 : Forces 13 101 10 [1,4,7,0,3,0,8,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35625 : Forces 13 101 9 [1,4,7,0,3,0,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step75711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75712⟩, True.intro⟩, step75713⟩, True.intro⟩, step75714⟩, step75715⟩, True.intro⟩, step75716⟩, True.intro⟩
  decide +kernel

theorem step75717 : Forces 13 101 10 [1,4,7,0,3,0,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75718 : Forces 13 101 10 [1,4,7,9,3,0,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75719 : Forces 13 101 10 [1,4,7,0,3,9,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135686 : Forces 13 101 11 [1,4,7,0,3,0,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135687 : Forces 13 101 11 [1,4,7,10,3,0,9,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step418819 : Forces 13 101 15 [1,4,7,0,3,10,9,8,0,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step418820 : Forces 13 101 15 [1,4,7,14,3,10,9,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418821 : Forces 13 101 15 [1,4,7,0,3,10,9,8,14,6,0,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step418822 : Forces 13 101 15 [1,4,7,0,3,10,9,8,0,6,14,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378038 : Forces 13 101 14 [1,4,7,0,3,10,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step418819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418821⟩, True.intro⟩, step418822⟩, True.intro⟩
  decide +kernel

theorem step305039 : Forces 13 101 13 [1,4,7,0,3,10,9,8,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step378038
  decide +kernel

theorem step212382 : Forces 13 101 12 [1,4,7,0,3,10,9,8,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step305039
  decide +kernel

theorem step135688 : Forces 13 101 11 [1,4,7,0,3,10,9,8,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step212382
  decide +kernel

theorem step135689 : Forces 13 101 11 [1,4,7,0,3,0,9,8,10,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135690 : Forces 13 101 11 [1,4,7,0,3,0,9,8,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75720 : Forces 13 101 10 [1,4,7,0,3,0,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step135686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135687⟩, True.intro⟩, step135688⟩, True.intro⟩, True.intro⟩, step135689⟩, True.intro⟩, step135690⟩, True.intro⟩
  decide +kernel

theorem step75721 : Forces 13 101 10 [1,4,7,0,3,0,0,8,9,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75722 : Forces 13 101 10 [1,4,7,0,3,0,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35626 : Forces 13 101 9 [1,4,7,0,3,0,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step75717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75718⟩, True.intro⟩, step75719⟩, step75720⟩, True.intro⟩, step75721⟩, True.intro⟩, step75722⟩, True.intro⟩
  decide +kernel

theorem step75723 : Forces 13 101 10 [1,4,7,0,3,0,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831478a41852082902),(1,p 0x64c5a862d24d344731468841842082102),(1,p 0x3262d44d13c63142908)] ?_
  decide +kernel

theorem step75724 : Forces 13 101 10 [1,4,7,9,3,0,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75725 : Forces 13 101 10 [1,4,7,0,3,9,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135691 : Forces 13 101 11 [1,4,7,0,3,0,9,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135692 : Forces 13 101 11 [1,4,7,10,3,0,9,0,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135693 : Forces 13 101 11 [1,4,7,0,3,10,9,0,8,6,0,2] [] Required := by
  refine priced 80 [(1,p 0x19316a18b499290714830a41478e41862083102),(6,p 0x19316a18b495290710830841478c41852082902),(18,p 0xc5ac4210)] ?_
  decide +kernel

theorem step135694 : Forces 13 101 11 [1,4,7,0,3,0,9,10,8,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135695 : Forces 13 101 11 [1,4,7,0,3,0,9,0,8,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75726 : Forces 13 101 10 [1,4,7,0,3,0,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step135691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135692⟩, True.intro⟩, step135693⟩, True.intro⟩, step135694⟩, True.intro⟩, True.intro⟩, step135695⟩, True.intro⟩
  decide +kernel

theorem step75727 : Forces 13 101 10 [1,4,7,0,3,0,0,9,8,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75728 : Forces 13 101 10 [1,4,7,0,3,0,0,0,8,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35627 : Forces 13 101 9 [1,4,7,0,3,0,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step75723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75724⟩, True.intro⟩, step75725⟩, step75726⟩, step75727⟩, True.intro⟩, True.intro⟩, step75728⟩, True.intro⟩
  decide +kernel

theorem step35628 : Forces 13 101 9 [1,4,7,0,3,0,0,0,0,6,8,2] [] Required := by
  refine priced 10002 [(667,p 0x195513c731468a41852082902),(666,p 0x154513463142908),(2000,p 0x1544f3463142108),(667,p 0x1344f3463142108),(3333,p 0x2239ce)] ?_
  decide +kernel

theorem step15873 : Forces 13 101 8 [1,4,7,0,3,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step35622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35623⟩, True.intro⟩, step35624⟩, step35625⟩, step35626⟩, step35627⟩, True.intro⟩, step35628⟩, True.intro⟩
  decide +kernel

theorem step35629 : Forces 13 101 9 [1,4,0,7,3,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step35630 : Forces 13 101 9 [1,4,8,7,3,0,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step35631 : Forces 13 101 9 [1,4,0,7,3,8,0,0,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step75729 : Forces 13 101 10 [1,4,0,7,3,0,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75730 : Forces 13 101 10 [1,4,9,7,3,0,8,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step75731 : Forces 13 101 10 [1,4,0,7,3,9,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step75732 : Forces 13 101 10 [1,4,0,7,3,0,8,9,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75733 : Forces 13 101 10 [1,4,0,7,3,0,8,0,9,6,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316932520e4c831439882c518828c2),(371,p 0x3262d431692a520e44831439882c518828c2),(370,p 0x3262d431692a4a0e44831439882c518828c2),(370,p 0x325ad421081a318a),(1482,p 0x5ad6)] ?_
  decide +kernel

theorem step305040 : Forces 13 101 13 [1,4,0,7,3,0,8,0,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305041 : Forces 13 101 13 [1,4,12,7,3,0,8,0,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305042 : Forces 13 101 13 [1,4,0,7,3,12,8,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step378039 : Forces 13 101 14 [1,4,0,7,3,0,8,12,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378040 : Forces 13 101 14 [1,4,13,7,3,0,8,12,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418823 : Forces 13 101 15 [1,4,0,7,3,13,8,12,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418824 : Forces 13 101 15 [1,4,14,7,3,13,8,12,0,6,9,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step418825 : Forces 13 101 15 [1,4,0,7,3,13,8,12,14,6,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step378041 : Forces 13 101 14 [1,4,0,7,3,13,8,12,0,6,9,2] [] Required := by
  refine splitGap ?_ step418823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378042 : Forces 13 101 14 [1,4,0,7,3,0,8,12,13,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305043 : Forces 13 101 13 [1,4,0,7,3,0,8,12,0,6,9,2] [] Required := by
  refine splitGap ?_ step378039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378040⟩, True.intro⟩, True.intro⟩, step378041⟩, True.intro⟩, True.intro⟩, step378042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378043 : Forces 13 101 14 [1,4,0,7,3,0,8,0,12,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378044 : Forces 13 101 14 [1,4,13,7,3,0,8,0,12,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418826 : Forces 13 101 15 [1,4,0,7,3,13,8,0,12,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418827 : Forces 13 101 15 [1,4,14,7,3,13,8,0,12,6,9,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step450937 : Forces 13 101 20 [1,4,0,7,3,13,8,14,12,6,9,2] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450938 : Forces 13 101 20 [1,4,19,7,3,13,8,14,12,6,9,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step450679 : Forces 13 101 19 [1,4,0,7,3,13,8,14,12,6,9,2] [] Required := by
  refine splitGap ?_ step450937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449943 : Forces 13 101 18 [1,4,0,7,3,13,8,14,12,6,9,2] [] Required := by
  refine advance 8 10 ?_ step450679
  decide +kernel

theorem step446786 : Forces 13 101 17 [1,4,0,7,3,13,8,14,12,6,9,2] [] Required := by
  refine advance 9 12 ?_ step449943
  decide +kernel

theorem step438721 : Forces 13 101 16 [1,4,0,7,3,13,8,14,12,6,9,2] [] Required := by
  refine advance 4 6 ?_ step446786
  decide +kernel

theorem step418828 : Forces 13 101 15 [1,4,0,7,3,13,8,14,12,6,9,2] [] Required := by
  refine advance 9 11 ?_ step438721
  decide +kernel

theorem step378045 : Forces 13 101 14 [1,4,0,7,3,13,8,0,12,6,9,2] [] Required := by
  refine splitGap ?_ step418826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378046 : Forces 13 101 14 [1,4,0,7,3,0,8,13,12,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305044 : Forces 13 101 13 [1,4,0,7,3,0,8,0,12,6,9,2] [] Required := by
  refine splitGap ?_ step378043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378044⟩, True.intro⟩, True.intro⟩, step378045⟩, True.intro⟩, step378046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212383 : Forces 13 101 12 [1,4,0,7,3,0,8,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step305040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305041⟩, True.intro⟩, True.intro⟩, step305042⟩, True.intro⟩, step305043⟩, step305044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135696 : Forces 13 101 11 [1,4,0,7,3,0,8,0,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step212383
  decide +kernel

theorem step75734 : Forces 13 101 10 [1,4,0,7,3,0,8,0,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step135696
  decide +kernel

theorem step35632 : Forces 13 101 9 [1,4,0,7,3,0,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step75729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75730⟩, True.intro⟩, True.intro⟩, step75731⟩, True.intro⟩, step75732⟩, step75733⟩, True.intro⟩, step75734⟩, True.intro⟩
  decide +kernel

theorem step35633 : Forces 13 101 9 [1,4,0,7,3,0,0,8,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step35634 : Forces 13 101 9 [1,4,0,7,3,0,0,0,8,6,0,2] [] Required := by
  refine priced 10000 [(864,p 0x64c5a862d265544831439882c518828c2),(247,p 0x64c5a862d25533c731439882c518828c2),(124,p 0x192d6a2279a318a),(617,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step35635 : Forces 13 101 9 [1,4,0,7,3,0,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step15874 : Forces 13 101 8 [1,4,0,7,3,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step35629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35630⟩, True.intro⟩, True.intro⟩, step35631⟩, step35632⟩, step35633⟩, step35634⟩, True.intro⟩, step35635⟩, True.intro⟩
  decide +kernel

theorem step35636 : Forces 13 101 9 [1,4,0,0,3,7,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step75735 : Forces 13 101 10 [1,4,8,0,3,7,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step75736 : Forces 13 101 10 [1,4,8,9,3,7,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75737 : Forces 13 101 10 [1,4,8,0,3,7,9,0,0,6,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941478e41862083102),(1111,p 0xc98b51544841c2908),(555,p 0x316b264210)] ?_
  decide +kernel

theorem step212384 : Forces 13 101 12 [1,4,8,0,3,7,0,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step212385 : Forces 13 101 12 [1,4,8,11,3,7,0,9,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step212386 : Forces 13 101 12 [1,4,8,0,3,7,11,9,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a326250292712930949478c41862083102),(769,p 0xc5ac4a52),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step212387 : Forces 13 101 12 [1,4,8,0,3,7,0,9,11,6,0,2] [] Required := by
  refine priced 9998 [(128,p 0x19316a18b48c5a0a94730a39478c41862083102),(641,p 0x19316a18b48c5a0a92730839478c41862083102),(1923,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step212388 : Forces 13 101 12 [1,4,8,0,3,7,0,9,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step135697 : Forces 13 101 11 [1,4,8,0,3,7,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step212384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212385⟩, True.intro⟩, True.intro⟩, step212386⟩, True.intro⟩, step212387⟩, True.intro⟩, step212388⟩, True.intro⟩
  decide +kernel

theorem step75738 : Forces 13 101 10 [1,4,8,0,3,7,0,9,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step135697
  decide +kernel

theorem step75739 : Forces 13 101 10 [1,4,8,0,3,7,0,0,9,6,0,2] [] Required := by
  refine priced 9998 [(143,p 0x3262d4316932a94730939478e41862083102),(571,p 0x3262d4316932a92730839478c41862083102),(286,p 0x19316a2278e73073942908),(1571,p 0x316b2239ce)] ?_
  decide +kernel

theorem step75740 : Forces 13 101 10 [1,4,8,0,3,7,0,0,0,6,9,2] [] Required := by
  refine priced 20 [(1,p 0xcaa890730739468a41852082902),(4,p 0xaa278e73073942908),(3,p 0x1544739c2108)] ?_
  decide +kernel

theorem step35637 : Forces 13 101 9 [1,4,8,0,3,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step75735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75736⟩, True.intro⟩, True.intro⟩, step75737⟩, step75738⟩, step75739⟩, True.intro⟩, step75740⟩, True.intro⟩
  decide +kernel

theorem step35638 : Forces 13 101 9 [1,4,0,8,3,7,0,0,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step35639 : Forces 13 101 9 [1,4,0,0,3,7,8,0,0,6,0,2] [] Required := by
  refine priced 10004 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(416,p 0x19316a2a990838d1c318818c2),(209,p 0x19316a2a890838d1c318818c2),(416,p 0x19316a2a890838b1c318818c2),(417,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step75741 : Forces 13 101 10 [1,4,0,0,3,7,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212389 : Forces 13 101 12 [1,4,9,0,3,7,0,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step212390 : Forces 13 101 12 [1,4,9,11,3,7,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step305045 : Forces 13 101 13 [1,4,9,0,3,7,11,8,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step305046 : Forces 13 101 13 [1,4,9,12,3,7,11,8,0,6,0,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step305047 : Forces 13 101 13 [1,4,9,0,3,7,11,8,12,6,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step305048 : Forces 13 101 13 [1,4,9,0,3,7,11,8,0,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step212391 : Forces 13 101 12 [1,4,9,0,3,7,11,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step305045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305047⟩, True.intro⟩, step305048⟩, True.intro⟩
  decide +kernel

theorem step212392 : Forces 13 101 12 [1,4,9,0,3,7,0,8,11,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce),(384,p 0x62d6)] ?_
  decide +kernel

theorem step212393 : Forces 13 101 12 [1,4,9,0,3,7,0,8,0,6,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step135698 : Forces 13 101 11 [1,4,9,0,3,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step212389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212390⟩, True.intro⟩, True.intro⟩, step212391⟩, True.intro⟩, step212392⟩, True.intro⟩, step212393⟩, True.intro⟩
  decide +kernel

theorem step75742 : Forces 13 101 10 [1,4,9,0,3,7,0,8,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step135698
  decide +kernel

theorem step75743 : Forces 13 101 10 [1,4,0,9,3,7,0,8,0,6,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step75744 : Forces 13 101 10 [1,4,0,0,3,7,9,8,0,6,0,2] [] Required := by
  refine priced 10005 [(161,p 0x3262d464c4a0624e29261492913c618830c2),(162,p 0x3262d464c4a0524e292612929134618830c2),(1774,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step212394 : Forces 13 101 12 [1,4,0,0,3,7,0,8,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step212395 : Forces 13 101 12 [1,4,11,0,3,7,0,8,9,6,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step212396 : Forces 13 101 12 [1,4,0,11,3,7,0,8,9,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0x19316a18b48c5a0a94730939441c834618830c2),(166,p 0x19316a18b48c5a0990730839439c834618830c2)] ?_
  decide +kernel

theorem step212397 : Forces 13 101 12 [1,4,0,0,3,7,11,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step212398 : Forces 13 101 12 [1,4,0,0,3,7,0,8,9,6,11,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135699 : Forces 13 101 11 [1,4,0,0,3,7,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step212394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212395⟩, step212396⟩, True.intro⟩, True.intro⟩, step212397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212398⟩, True.intro⟩
  decide +kernel

theorem step75745 : Forces 13 101 10 [1,4,0,0,3,7,0,8,9,6,0,2] [] Required := by
  refine advance 4 6 ?_ step135699
  decide +kernel

theorem step305049 : Forces 13 101 13 [1,4,0,0,3,7,0,8,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305050 : Forces 13 101 13 [1,4,12,0,3,7,0,8,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305051 : Forces 13 101 13 [1,4,0,12,3,7,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step378047 : Forces 13 101 14 [1,4,0,0,3,7,12,8,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step378048 : Forces 13 101 14 [1,4,13,0,3,7,12,8,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418829 : Forces 13 101 15 [1,4,0,13,3,7,12,8,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418830 : Forces 13 101 15 [1,4,14,13,3,7,12,8,0,6,9,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step418831 : Forces 13 101 15 [1,4,0,13,3,7,12,8,14,6,9,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step378049 : Forces 13 101 14 [1,4,0,13,3,7,12,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step418829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378050 : Forces 13 101 14 [1,4,0,0,3,7,12,8,13,6,9,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step305052 : Forces 13 101 13 [1,4,0,0,3,7,12,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step378047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378048⟩, step378049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378051 : Forces 13 101 14 [1,4,0,0,3,7,0,8,12,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378052 : Forces 13 101 14 [1,4,13,0,3,7,0,8,12,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418832 : Forces 13 101 15 [1,4,0,13,3,7,0,8,12,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418833 : Forces 13 101 15 [1,4,14,13,3,7,0,8,12,6,9,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step418834 : Forces 13 101 15 [1,4,0,13,3,7,14,8,12,6,9,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step378053 : Forces 13 101 14 [1,4,0,13,3,7,0,8,12,6,9,2] [] Required := by
  refine splitGap ?_ step418832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378054 : Forces 13 101 14 [1,4,0,0,3,7,13,8,12,6,9,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step305053 : Forces 13 101 13 [1,4,0,0,3,7,0,8,12,6,9,2] [] Required := by
  refine splitGap ?_ step378051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378052⟩, step378053⟩, True.intro⟩, True.intro⟩, step378054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212399 : Forces 13 101 12 [1,4,0,0,3,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step305049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305050⟩, step305051⟩, True.intro⟩, True.intro⟩, step305052⟩, True.intro⟩, step305053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135700 : Forces 13 101 11 [1,4,0,0,3,7,0,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step212399
  decide +kernel

theorem step75746 : Forces 13 101 10 [1,4,0,0,3,7,0,8,0,6,9,2] [] Required := by
  refine advance 4 6 ?_ step135700
  decide +kernel

theorem step35640 : Forces 13 101 9 [1,4,0,0,3,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step75741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75742⟩, step75743⟩, True.intro⟩, True.intro⟩, step75744⟩, True.intro⟩, step75745⟩, True.intro⟩, step75746⟩, True.intro⟩
  decide +kernel

theorem step75747 : Forces 13 101 10 [1,4,0,0,3,7,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step75748 : Forces 13 101 10 [1,4,9,0,3,7,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step75749 : Forces 13 101 10 [1,4,0,9,3,7,0,0,8,6,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316932a92730939439c834618830c2),(454,p 0x3262d431692a990730739439c834518828c2),(1818,p 0x316b2239ce)] ?_
  decide +kernel

theorem step212400 : Forces 13 101 12 [1,4,0,0,3,7,9,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step212401 : Forces 13 101 12 [1,4,11,0,3,7,9,0,8,6,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step212402 : Forces 13 101 12 [1,4,0,11,3,7,9,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step212403 : Forces 13 101 12 [1,4,0,0,3,7,9,11,8,6,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step212404 : Forces 13 101 12 [1,4,0,0,3,7,9,0,8,6,11,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135701 : Forces 13 101 11 [1,4,0,0,3,7,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step212400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212401⟩, step212402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212403⟩, True.intro⟩, True.intro⟩, step212404⟩, True.intro⟩
  decide +kernel

theorem step75750 : Forces 13 101 10 [1,4,0,0,3,7,9,0,8,6,0,2] [] Required := by
  refine advance 4 6 ?_ step135701
  decide +kernel

theorem step75751 : Forces 13 101 10 [1,4,0,0,3,7,0,9,8,6,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step75752 : Forces 13 101 10 [1,4,0,0,3,7,0,0,8,6,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] ?_
  decide +kernel

theorem step35641 : Forces 13 101 9 [1,4,0,0,3,7,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step75747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75748⟩, step75749⟩, True.intro⟩, True.intro⟩, step75750⟩, step75751⟩, True.intro⟩, True.intro⟩, step75752⟩, True.intro⟩
  decide +kernel

theorem step35642 : Forces 13 101 9 [1,4,0,0,3,7,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step15875 : Forces 13 101 8 [1,4,0,0,3,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step35636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35637⟩, step35638⟩, True.intro⟩, True.intro⟩, step35639⟩, step35640⟩, step35641⟩, True.intro⟩, step35642⟩, True.intro⟩
  decide +kernel

end Pure13L101
