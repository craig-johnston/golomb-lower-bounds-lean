import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44066 : Forces 13 101 9 [2,1,0,0,6,0,0,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44067 : Forces 13 101 9 [2,1,8,0,6,0,0,7,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44068 : Forces 13 101 9 [2,1,0,8,6,0,0,7,0,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154320 : Forces 13 101 11 [2,1,0,0,6,8,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154321 : Forces 13 101 11 [2,1,10,0,6,8,0,7,0,0,4,5] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a0992730939478c41862083102),(1282,p 0xca64a504473982908),(769,p 0x2e992940739c2108),(257,p 0x94a439ce)] ?_
  decide +kernel

theorem step154322 : Forces 13 101 11 [2,1,0,10,6,8,0,7,0,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step235726 : Forces 13 101 12 [2,1,0,0,6,8,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235727 : Forces 13 101 12 [2,1,11,0,6,8,10,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step235728 : Forces 13 101 12 [2,1,0,11,6,8,10,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235729 : Forces 13 101 12 [2,1,0,0,6,8,10,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step331342 : Forces 13 101 13 [2,1,0,0,6,8,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step331343 : Forces 13 101 13 [2,1,12,0,6,8,10,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331344 : Forces 13 101 13 [2,1,0,12,6,8,10,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331345 : Forces 13 101 13 [2,1,0,0,6,8,10,7,12,11,4,5] [] Required := by
  refine priced 9999 [(833,p 0xf2c518828c2),(834,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step235730 : Forces 13 101 12 [2,1,0,0,6,8,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331343⟩, step331344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154323 : Forces 13 101 11 [2,1,0,0,6,8,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235727⟩, step235728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235729⟩, step235730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235731 : Forces 13 101 12 [2,1,0,0,6,8,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235732 : Forces 13 101 12 [2,1,11,0,6,8,0,7,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step235733 : Forces 13 101 12 [2,1,0,11,6,8,0,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step331346 : Forces 13 101 13 [2,1,0,0,6,8,11,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331347 : Forces 13 101 13 [2,1,12,0,6,8,11,7,10,0,4,5] [] Required := by
  refine priced 10004 [(667,p 0x19314918a40b51c78c41862083102),(1333,p 0xb5282108)] ?_
  decide +kernel

theorem step331348 : Forces 13 101 13 [2,1,0,12,6,8,11,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331349 : Forces 13 101 13 [2,1,0,0,6,8,11,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step235734 : Forces 13 101 12 [2,1,0,0,6,8,11,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step331346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331347⟩, step331348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331350 : Forces 13 101 13 [2,1,0,0,6,8,0,7,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331351 : Forces 13 101 13 [2,1,12,0,6,8,0,7,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331352 : Forces 13 101 13 [2,1,0,12,6,8,0,7,10,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x992730839439c82c518828c2)] ?_
  decide +kernel

theorem step331353 : Forces 13 101 13 [2,1,0,0,6,8,12,7,10,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step235735 : Forces 13 101 12 [2,1,0,0,6,8,0,7,10,11,4,5] [] Required := by
  refine splitGap ?_ step331350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331351⟩, step331352⟩, True.intro⟩, True.intro⟩, step331353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154324 : Forces 13 101 11 [2,1,0,0,6,8,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step235731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235732⟩, step235733⟩, True.intro⟩, True.intro⟩, step235734⟩, True.intro⟩, True.intro⟩, step235735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154325 : Forces 13 101 11 [2,1,0,0,6,8,0,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91172 : Forces 13 101 10 [2,1,0,0,6,8,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154321⟩, step154322⟩, True.intro⟩, True.intro⟩, step154323⟩, True.intro⟩, step154324⟩, step154325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44069 : Forces 13 101 9 [2,1,0,0,6,8,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91172
  decide +kernel

theorem step154326 : Forces 13 101 11 [2,1,0,0,6,0,8,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154327 : Forces 13 101 11 [2,1,10,0,6,0,8,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step235736 : Forces 13 101 12 [2,1,0,10,6,0,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step235737 : Forces 13 101 12 [2,1,11,10,6,0,8,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step331354 : Forces 13 101 13 [2,1,0,10,6,11,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331355 : Forces 13 101 13 [2,1,12,10,6,11,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331356 : Forces 13 101 13 [2,1,0,10,6,11,8,7,12,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step331357 : Forces 13 101 13 [2,1,0,10,6,11,8,7,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235738 : Forces 13 101 12 [2,1,0,10,6,11,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331356⟩, step331357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235739 : Forces 13 101 12 [2,1,0,10,6,0,8,7,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235740 : Forces 13 101 12 [2,1,0,10,6,0,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154328 : Forces 13 101 11 [2,1,0,10,6,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235737⟩, True.intro⟩, True.intro⟩, step235738⟩, True.intro⟩, True.intro⟩, step235739⟩, step235740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235741 : Forces 13 101 12 [2,1,0,0,6,10,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235742 : Forces 13 101 12 [2,1,11,0,6,10,8,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step331358 : Forces 13 101 13 [2,1,0,11,6,10,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331359 : Forces 13 101 13 [2,1,12,11,6,10,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331360 : Forces 13 101 13 [2,1,0,11,6,10,8,7,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331361 : Forces 13 101 13 [2,1,0,11,6,10,8,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235743 : Forces 13 101 12 [2,1,0,11,6,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331360⟩, step331361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235744 : Forces 13 101 12 [2,1,0,0,6,10,8,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235745 : Forces 13 101 12 [2,1,0,0,6,10,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154329 : Forces 13 101 11 [2,1,0,0,6,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235742⟩, step235743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235744⟩, step235745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235746 : Forces 13 101 12 [2,1,0,0,6,0,8,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step235747 : Forces 13 101 12 [2,1,11,0,6,0,8,7,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step235748 : Forces 13 101 12 [2,1,0,11,6,0,8,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step235749 : Forces 13 101 12 [2,1,0,0,6,11,8,7,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step235750 : Forces 13 101 12 [2,1,0,0,6,0,8,7,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154330 : Forces 13 101 11 [2,1,0,0,6,0,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step235746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235747⟩, step235748⟩, True.intro⟩, step235749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235751 : Forces 13 101 12 [2,1,0,0,6,0,8,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step235752 : Forces 13 101 12 [2,1,11,0,6,0,8,7,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331362 : Forces 13 101 13 [2,1,0,11,6,0,8,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331363 : Forces 13 101 13 [2,1,12,11,6,0,8,7,0,10,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step395459 : Forces 13 101 14 [2,1,0,11,6,12,8,7,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395460 : Forces 13 101 14 [2,1,13,11,6,12,8,7,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395461 : Forces 13 101 14 [2,1,0,11,6,12,8,7,13,10,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step331364 : Forces 13 101 13 [2,1,0,11,6,12,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step395459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331365 : Forces 13 101 13 [2,1,0,11,6,0,8,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step235753 : Forces 13 101 12 [2,1,0,11,6,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step331362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331363⟩, True.intro⟩, True.intro⟩, step331364⟩, True.intro⟩, True.intro⟩, step331365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235754 : Forces 13 101 12 [2,1,0,0,6,11,8,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step235755 : Forces 13 101 12 [2,1,0,0,6,0,8,7,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154331 : Forces 13 101 11 [2,1,0,0,6,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step235751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235752⟩, step235753⟩, True.intro⟩, step235754⟩, True.intro⟩, True.intro⟩, step235755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91173 : Forces 13 101 10 [2,1,0,0,6,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154327⟩, step154328⟩, True.intro⟩, step154329⟩, True.intro⟩, True.intro⟩, step154330⟩, step154331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44070 : Forces 13 101 9 [2,1,0,0,6,0,8,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91173
  decide +kernel

theorem step44071 : Forces 13 101 9 [2,1,0,0,6,0,0,7,8,0,4,5] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step154332 : Forces 13 101 11 [2,1,0,0,6,0,0,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step154333 : Forces 13 101 11 [2,1,10,0,6,0,0,7,0,8,4,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step154334 : Forces 13 101 11 [2,1,0,10,6,0,0,7,0,8,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step235756 : Forces 13 101 12 [2,1,0,0,6,10,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step235757 : Forces 13 101 12 [2,1,11,0,6,10,0,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step235758 : Forces 13 101 12 [2,1,0,11,6,10,0,7,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step395462 : Forces 13 101 14 [2,1,0,0,6,10,11,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step395463 : Forces 13 101 14 [2,1,13,0,6,10,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step428858 : Forces 13 101 15 [2,1,0,13,6,10,11,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428859 : Forces 13 101 15 [2,1,14,13,6,10,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428860 : Forces 13 101 15 [2,1,0,13,6,10,11,7,14,8,4,5] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step395464 : Forces 13 101 14 [2,1,0,13,6,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step428858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395465 : Forces 13 101 14 [2,1,0,0,6,10,11,7,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step331366 : Forces 13 101 13 [2,1,0,0,6,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step395462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395463⟩, step395464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235759 : Forces 13 101 12 [2,1,0,0,6,10,11,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331366
  decide +kernel

theorem step235760 : Forces 13 101 12 [2,1,0,0,6,10,0,7,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step154335 : Forces 13 101 11 [2,1,0,0,6,10,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step235756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235757⟩, step235758⟩, True.intro⟩, True.intro⟩, step235759⟩, True.intro⟩, step235760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154336 : Forces 13 101 11 [2,1,0,0,6,0,10,7,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step154337 : Forces 13 101 11 [2,1,0,0,6,0,0,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step91174 : Forces 13 101 10 [2,1,0,0,6,0,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step154332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154333⟩, step154334⟩, True.intro⟩, step154335⟩, step154336⟩, True.intro⟩, step154337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44072 : Forces 13 101 9 [2,1,0,0,6,0,0,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91174
  decide +kernel

theorem step19661 : Forces 13 101 8 [2,1,0,0,6,0,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step44066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44067⟩, step44068⟩, True.intro⟩, step44069⟩, step44070⟩, True.intro⟩, step44071⟩, step44072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44073 : Forces 13 101 9 [2,1,0,0,6,0,0,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44074 : Forces 13 101 9 [2,1,8,0,6,0,0,0,7,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44075 : Forces 13 101 9 [2,1,0,8,6,0,0,0,7,0,4,5] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154338 : Forces 13 101 11 [2,1,0,0,6,8,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step154339 : Forces 13 101 11 [2,1,10,0,6,8,0,0,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step235761 : Forces 13 101 12 [2,1,0,10,6,8,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235762 : Forces 13 101 12 [2,1,11,10,6,8,0,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331367 : Forces 13 101 13 [2,1,0,10,6,8,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331368 : Forces 13 101 13 [2,1,12,10,6,8,11,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step331369 : Forces 13 101 13 [2,1,0,10,6,8,11,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step331370 : Forces 13 101 13 [2,1,0,10,6,8,11,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235763 : Forces 13 101 12 [2,1,0,10,6,8,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331369⟩, True.intro⟩, step331370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235764 : Forces 13 101 12 [2,1,0,10,6,8,0,11,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step331371 : Forces 13 101 13 [2,1,0,10,6,8,0,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step331372 : Forces 13 101 13 [2,1,12,10,6,8,0,0,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331373 : Forces 13 101 13 [2,1,0,10,6,8,12,0,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step331374 : Forces 13 101 13 [2,1,0,10,6,8,0,12,7,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x992730839439c82c518828c2)] ?_
  decide +kernel

theorem step235765 : Forces 13 101 12 [2,1,0,10,6,8,0,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step331371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331373⟩, step331374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154340 : Forces 13 101 11 [2,1,0,10,6,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step235761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235763⟩, step235764⟩, True.intro⟩, step235765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235766 : Forces 13 101 12 [2,1,0,0,6,8,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235767 : Forces 13 101 12 [2,1,11,0,6,8,10,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331375 : Forces 13 101 13 [2,1,0,11,6,8,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331376 : Forces 13 101 13 [2,1,12,11,6,8,10,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step331377 : Forces 13 101 13 [2,1,0,11,6,8,10,12,7,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step395466 : Forces 13 101 14 [2,1,0,11,6,8,10,0,7,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395467 : Forces 13 101 14 [2,1,13,11,6,8,10,0,7,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395468 : Forces 13 101 14 [2,1,0,11,6,8,10,13,7,12,4,5] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step331378 : Forces 13 101 13 [2,1,0,11,6,8,10,0,7,12,4,5] [] Required := by
  refine splitGap ?_ step395466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235768 : Forces 13 101 12 [2,1,0,11,6,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331377⟩, True.intro⟩, step331378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235769 : Forces 13 101 12 [2,1,0,0,6,8,10,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235770 : Forces 13 101 12 [2,1,0,0,6,8,10,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step154341 : Forces 13 101 11 [2,1,0,0,6,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step235766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235767⟩, step235768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235769⟩, True.intro⟩, step235770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235771 : Forces 13 101 12 [2,1,0,0,6,8,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235772 : Forces 13 101 12 [2,1,11,0,6,8,0,10,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step235773 : Forces 13 101 12 [2,1,0,11,6,8,0,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step331379 : Forces 13 101 13 [2,1,0,0,6,8,11,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step448892 : Forces 13 101 17 [2,1,12,0,6,8,11,10,7,0,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448893 : Forces 13 101 17 [2,1,12,16,6,8,11,10,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step448894 : Forces 13 101 17 [2,1,12,0,6,8,11,10,7,16,4,5] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443130 : Forces 13 101 16 [2,1,12,0,6,8,11,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step448892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428861 : Forces 13 101 15 [2,1,12,0,6,8,11,10,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step443130
  decide +kernel

theorem step395469 : Forces 13 101 14 [2,1,12,0,6,8,11,10,7,0,4,5] [] Required := by
  refine advance 4 6 ?_ step428861
  decide +kernel

theorem step331380 : Forces 13 101 13 [2,1,12,0,6,8,11,10,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step395469
  decide +kernel

theorem step331381 : Forces 13 101 13 [2,1,0,12,6,8,11,10,7,0,4,5] [] Required := by
  refine priced 10000 [(667,p 0xc98a48c520528e34518828c2),(333,p 0x64c5245a9034518828c2)] ?_
  decide +kernel

theorem step331382 : Forces 13 101 13 [2,1,0,0,6,8,11,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235774 : Forces 13 101 12 [2,1,0,0,6,8,11,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step331379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331380⟩, step331381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331383 : Forces 13 101 13 [2,1,0,0,6,8,0,10,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331384 : Forces 13 101 13 [2,1,12,0,6,8,0,10,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331385 : Forces 13 101 13 [2,1,0,12,6,8,0,10,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step331386 : Forces 13 101 13 [2,1,0,0,6,8,12,10,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step235775 : Forces 13 101 12 [2,1,0,0,6,8,0,10,7,11,4,5] [] Required := by
  refine splitGap ?_ step331383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331384⟩, step331385⟩, True.intro⟩, True.intro⟩, step331386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154342 : Forces 13 101 11 [2,1,0,0,6,8,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step235771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235772⟩, step235773⟩, True.intro⟩, True.intro⟩, step235774⟩, True.intro⟩, True.intro⟩, step235775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154343 : Forces 13 101 11 [2,1,0,0,6,8,0,0,7,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91175 : Forces 13 101 10 [2,1,0,0,6,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154339⟩, step154340⟩, True.intro⟩, True.intro⟩, step154341⟩, step154342⟩, True.intro⟩, step154343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44076 : Forces 13 101 9 [2,1,0,0,6,8,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91175
  decide +kernel

theorem step154344 : Forces 13 101 11 [2,1,0,0,6,0,8,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step154345 : Forces 13 101 11 [2,1,10,0,6,0,8,0,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step235776 : Forces 13 101 12 [2,1,0,10,6,0,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235777 : Forces 13 101 12 [2,1,11,10,6,0,8,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331387 : Forces 13 101 13 [2,1,0,10,6,11,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331388 : Forces 13 101 13 [2,1,12,10,6,11,8,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step331389 : Forces 13 101 13 [2,1,0,10,6,11,8,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step331390 : Forces 13 101 13 [2,1,0,10,6,11,8,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235778 : Forces 13 101 12 [2,1,0,10,6,11,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331389⟩, True.intro⟩, step331390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235779 : Forces 13 101 12 [2,1,0,10,6,0,8,11,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step331391 : Forces 13 101 13 [2,1,0,10,6,0,8,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331392 : Forces 13 101 13 [2,1,12,10,6,0,8,0,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331393 : Forces 13 101 13 [2,1,0,10,6,12,8,0,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step331394 : Forces 13 101 13 [2,1,0,10,6,0,8,12,7,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step235780 : Forces 13 101 12 [2,1,0,10,6,0,8,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step331391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331392⟩, True.intro⟩, True.intro⟩, step331393⟩, True.intro⟩, step331394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154346 : Forces 13 101 11 [2,1,0,10,6,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step235776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235777⟩, True.intro⟩, True.intro⟩, step235778⟩, True.intro⟩, step235779⟩, True.intro⟩, step235780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235781 : Forces 13 101 12 [2,1,0,0,6,10,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395470 : Forces 13 101 14 [2,1,11,0,6,10,8,0,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395471 : Forces 13 101 14 [2,1,11,13,6,10,8,0,7,0,4,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step443131 : Forces 13 101 16 [2,1,11,0,6,10,8,13,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443132 : Forces 13 101 16 [2,1,11,15,6,10,8,13,7,0,4,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step443133 : Forces 13 101 16 [2,1,11,0,6,10,8,13,7,15,4,5] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step428862 : Forces 13 101 15 [2,1,11,0,6,10,8,13,7,0,4,5] [] Required := by
  refine splitGap ?_ step443131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395472 : Forces 13 101 14 [2,1,11,0,6,10,8,13,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428862
  decide +kernel

theorem step395473 : Forces 13 101 14 [2,1,11,0,6,10,8,0,7,13,4,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step331395 : Forces 13 101 13 [2,1,11,0,6,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step395470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395472⟩, True.intro⟩, step395473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235782 : Forces 13 101 12 [2,1,11,0,6,10,8,0,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331395
  decide +kernel

theorem step331396 : Forces 13 101 13 [2,1,0,11,6,10,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331397 : Forces 13 101 13 [2,1,12,11,6,10,8,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step331398 : Forces 13 101 13 [2,1,0,11,6,10,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331399 : Forces 13 101 13 [2,1,0,11,6,10,8,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235783 : Forces 13 101 12 [2,1,0,11,6,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331398⟩, True.intro⟩, step331399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235784 : Forces 13 101 12 [2,1,0,0,6,10,8,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235785 : Forces 13 101 12 [2,1,0,0,6,10,8,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step154347 : Forces 13 101 11 [2,1,0,0,6,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step235781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235782⟩, step235783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235784⟩, True.intro⟩, step235785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235786 : Forces 13 101 12 [2,1,0,0,6,0,8,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395474 : Forces 13 101 14 [2,1,11,0,6,0,8,10,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395475 : Forces 13 101 14 [2,1,11,13,6,0,8,10,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443134 : Forces 13 101 16 [2,1,11,0,6,13,8,10,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443135 : Forces 13 101 16 [2,1,11,15,6,13,8,10,7,0,4,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step443136 : Forces 13 101 16 [2,1,11,0,6,13,8,10,7,15,4,5] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step428863 : Forces 13 101 15 [2,1,11,0,6,13,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step443134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395476 : Forces 13 101 14 [2,1,11,0,6,13,8,10,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428863
  decide +kernel

theorem step395477 : Forces 13 101 14 [2,1,11,0,6,0,8,10,7,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step331400 : Forces 13 101 13 [2,1,11,0,6,0,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step395474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395475⟩, True.intro⟩, step395476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235787 : Forces 13 101 12 [2,1,11,0,6,0,8,10,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331400
  decide +kernel

theorem step235788 : Forces 13 101 12 [2,1,0,11,6,0,8,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step235789 : Forces 13 101 12 [2,1,0,0,6,11,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step235790 : Forces 13 101 12 [2,1,0,0,6,0,8,10,7,11,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step154348 : Forces 13 101 11 [2,1,0,0,6,0,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step235786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235787⟩, step235788⟩, True.intro⟩, step235789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235791 : Forces 13 101 12 [2,1,0,0,6,0,8,0,7,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step235792 : Forces 13 101 12 [2,1,11,0,6,0,8,0,7,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step235793 : Forces 13 101 12 [2,1,0,11,6,0,8,0,7,10,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step235794 : Forces 13 101 12 [2,1,0,0,6,11,8,0,7,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step235795 : Forces 13 101 12 [2,1,0,0,6,0,8,11,7,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step154349 : Forces 13 101 11 [2,1,0,0,6,0,8,0,7,10,4,5] [] Required := by
  refine splitGap ?_ step235791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235792⟩, step235793⟩, True.intro⟩, step235794⟩, True.intro⟩, step235795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91176 : Forces 13 101 10 [2,1,0,0,6,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154345⟩, step154346⟩, True.intro⟩, step154347⟩, True.intro⟩, step154348⟩, True.intro⟩, step154349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44077 : Forces 13 101 9 [2,1,0,0,6,0,8,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91176
  decide +kernel

theorem step154350 : Forces 13 101 11 [2,1,0,0,6,0,0,8,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step154351 : Forces 13 101 11 [2,1,10,0,6,0,0,8,7,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0x19314918a4154c831468a41852082902),(555,p 0x19314916a4134c831468a41852082902),(556,p 0x1e318c)] ?_
  decide +kernel

theorem step154352 : Forces 13 101 11 [2,1,0,10,6,0,0,8,7,0,4,5] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c8314418834518828c2),(527,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step235796 : Forces 13 101 12 [2,1,0,0,6,10,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235797 : Forces 13 101 12 [2,1,11,0,6,10,0,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step235798 : Forces 13 101 12 [2,1,0,11,6,10,0,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step331401 : Forces 13 101 13 [2,1,0,0,6,10,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331402 : Forces 13 101 13 [2,1,12,0,6,10,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331403 : Forces 13 101 13 [2,1,0,12,6,10,11,8,7,0,4,5] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step331404 : Forces 13 101 13 [2,1,0,0,6,10,11,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step235799 : Forces 13 101 12 [2,1,0,0,6,10,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step331401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331402⟩, step331403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235800 : Forces 13 101 12 [2,1,0,0,6,10,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154353 : Forces 13 101 11 [2,1,0,0,6,10,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step235796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235797⟩, step235798⟩, True.intro⟩, True.intro⟩, step235799⟩, True.intro⟩, True.intro⟩, step235800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154354 : Forces 13 101 11 [2,1,0,0,6,0,10,8,7,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0x19314918a40a51c992628d2c518828c2),(555,p 0xc98a48b520990628d2c518828c2)] ?_
  decide +kernel

theorem step154355 : Forces 13 101 11 [2,1,0,0,6,0,0,8,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91177 : Forces 13 101 10 [2,1,0,0,6,0,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step154350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154351⟩, step154352⟩, True.intro⟩, step154353⟩, step154354⟩, True.intro⟩, True.intro⟩, step154355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44078 : Forces 13 101 9 [2,1,0,0,6,0,0,8,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91177
  decide +kernel

theorem step44079 : Forces 13 101 9 [2,1,0,0,6,0,0,0,7,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19662 : Forces 13 101 8 [2,1,0,0,6,0,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step44073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44074⟩, step44075⟩, True.intro⟩, step44076⟩, step44077⟩, step44078⟩, True.intro⟩, step44079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44080 : Forces 13 101 9 [2,1,0,0,6,0,0,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44081 : Forces 13 101 9 [2,1,8,0,6,0,0,0,0,7,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44082 : Forces 13 101 9 [2,1,0,8,6,0,0,0,0,7,4,5] [] Required := by
  refine priced 10000 [(278,p 0x196534c831439882c518828c2),(833,p 0x195d344731439882c518828c2),(278,p 0xaa279a318a),(1111,p 0x89e318c)] ?_
  decide +kernel

theorem step44083 : Forces 13 101 9 [2,1,0,0,6,8,0,0,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa278e730b1c318818c2),(3334,p 0x1344739c2108),(3333,p 0x4210)] ?_
  decide +kernel

theorem step154356 : Forces 13 101 11 [2,1,0,0,6,0,8,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step154357 : Forces 13 101 11 [2,1,10,0,6,0,8,0,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step154358 : Forces 13 101 11 [2,1,0,10,6,0,8,0,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step154359 : Forces 13 101 11 [2,1,0,0,6,10,8,0,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step331405 : Forces 13 101 13 [2,1,0,0,6,0,8,10,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step331406 : Forces 13 101 13 [2,1,12,0,6,0,8,10,0,7,4,5] [] Required := by
  refine priced 4 [(1,p 0x52523c63142908),(1,p 0x1494863182908)] ?_
  decide +kernel

theorem step331407 : Forces 13 101 13 [2,1,0,12,6,0,8,10,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331408 : Forces 13 101 13 [2,1,0,0,6,12,8,10,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331409 : Forces 13 101 13 [2,1,0,0,6,0,8,10,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step235801 : Forces 13 101 12 [2,1,0,0,6,0,8,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step331405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331406⟩, step331407⟩, True.intro⟩, step331408⟩, True.intro⟩, True.intro⟩, step331409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154360 : Forces 13 101 11 [2,1,0,0,6,0,8,10,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step235801
  decide +kernel

theorem step154361 : Forces 13 101 11 [2,1,0,0,6,0,8,0,10,7,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91178 : Forces 13 101 10 [2,1,0,0,6,0,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step154356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154357⟩, step154358⟩, True.intro⟩, step154359⟩, True.intro⟩, step154360⟩, step154361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44084 : Forces 13 101 9 [2,1,0,0,6,0,8,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91178
  decide +kernel

theorem step154362 : Forces 13 101 11 [2,1,0,0,6,0,0,8,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step154363 : Forces 13 101 11 [2,1,10,0,6,0,0,8,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step154364 : Forces 13 101 11 [2,1,0,10,6,0,0,8,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step154365 : Forces 13 101 11 [2,1,0,0,6,10,0,8,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step154366 : Forces 13 101 11 [2,1,0,0,6,0,10,8,0,7,4,5] [] Required := by
  refine priced 33 [(2,p 0xc98940a49c890628f2c518828c2),(4,p 0x5494a078c628b1c318818c2),(1,p 0x94a468c628b1c318818c2),(3,p 0x63182108)] ?_
  decide +kernel

theorem step154367 : Forces 13 101 11 [2,1,0,0,6,0,0,8,10,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91179 : Forces 13 101 10 [2,1,0,0,6,0,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step154362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154363⟩, step154364⟩, True.intro⟩, step154365⟩, step154366⟩, True.intro⟩, step154367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44085 : Forces 13 101 9 [2,1,0,0,6,0,0,8,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91179
  decide +kernel

theorem step44086 : Forces 13 101 9 [2,1,0,0,6,0,0,0,8,7,4,5] [] Required := by
  refine priced 9999 [(588,p 0xcaa890628f2c518820c2),(588,p 0xaa288e628d24418820c2),(589,p 0x8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19663 : Forces 13 101 8 [2,1,0,0,6,0,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step44080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44081⟩, step44082⟩, True.intro⟩, step44083⟩, step44084⟩, step44085⟩, step44086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19664 : Forces 13 101 8 [2,1,0,0,0,6,0,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19665 : Forces 13 101 8 [2,1,7,0,0,6,0,0,0,0,4,5] [] Required := by
  refine priced 10000 [(476,p 0x65965324e62268c41862083102),(794,p 0x6554d120e61a48841842082102),(159,p 0x5d34d120e61a2108),(793,p 0x5d344f1ce61a2108),(159,p 0x55344f1ce61a2108),(476,p 0x55344739c294a)] ?_
  decide +kernel

end Pure13L101
