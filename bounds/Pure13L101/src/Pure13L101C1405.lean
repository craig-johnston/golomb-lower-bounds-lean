import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39827 : Forces 13 101 9 [1,0,0,0,5,0,7,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step221763 : Forces 13 101 12 [1,8,0,0,5,0,7,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314905 : Forces 13 101 13 [1,8,11,0,5,0,7,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step385268 : Forces 13 101 14 [1,8,11,12,5,0,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385269 : Forces 13 101 14 [1,8,11,12,5,13,7,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step385270 : Forces 13 101 14 [1,8,11,12,5,0,7,3,13,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385271 : Forces 13 101 14 [1,8,11,12,5,0,7,3,0,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step314906 : Forces 13 101 13 [1,8,11,12,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385269⟩, True.intro⟩, True.intro⟩, step385270⟩, step385271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314907 : Forces 13 101 13 [1,8,11,0,5,12,7,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step314908 : Forces 13 101 13 [1,8,11,0,5,0,7,3,12,0,4,2] [] Required := by
  refine priced 34 [(1,p 0xc98a48c520628e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931478a41852082902)] ?_
  decide +kernel

theorem step385272 : Forces 13 101 14 [1,8,11,0,5,0,7,3,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385273 : Forces 13 101 14 [1,8,11,13,5,0,7,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step385274 : Forces 13 101 14 [1,8,11,0,5,13,7,3,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step385275 : Forces 13 101 14 [1,8,11,0,5,0,7,3,13,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step314909 : Forces 13 101 13 [1,8,11,0,5,0,7,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step385272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385273⟩, True.intro⟩, step385274⟩, True.intro⟩, True.intro⟩, step385275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221764 : Forces 13 101 12 [1,8,11,0,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314906⟩, True.intro⟩, step314907⟩, True.intro⟩, True.intro⟩, step314908⟩, step314909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314910 : Forces 13 101 13 [1,8,0,11,5,0,7,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step385276 : Forces 13 101 14 [1,8,12,11,5,0,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385277 : Forces 13 101 14 [1,8,12,11,5,13,7,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step385278 : Forces 13 101 14 [1,8,12,11,5,0,7,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step422740 : Forces 13 101 15 [1,8,12,11,5,0,7,3,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422741 : Forces 13 101 15 [1,8,12,11,5,14,7,3,0,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step422742 : Forces 13 101 15 [1,8,12,11,5,0,7,3,14,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step385279 : Forces 13 101 14 [1,8,12,11,5,0,7,3,0,13,4,2] [] Required := by
  refine splitGap ?_ step422740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422741⟩, True.intro⟩, True.intro⟩, step422742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314911 : Forces 13 101 13 [1,8,12,11,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385277⟩, True.intro⟩, True.intro⟩, step385278⟩, step385279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385280 : Forces 13 101 14 [1,8,0,11,5,12,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385281 : Forces 13 101 14 [1,8,13,11,5,12,7,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step385282 : Forces 13 101 14 [1,8,0,11,5,12,7,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step385283 : Forces 13 101 14 [1,8,0,11,5,12,7,3,0,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314912 : Forces 13 101 13 [1,8,0,11,5,12,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385282⟩, step385283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314913 : Forces 13 101 13 [1,8,0,11,5,0,7,3,12,0,4,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step314914 : Forces 13 101 13 [1,8,0,11,5,0,7,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step221765 : Forces 13 101 12 [1,8,0,11,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314911⟩, True.intro⟩, True.intro⟩, step314912⟩, True.intro⟩, True.intro⟩, step314913⟩, step314914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314915 : Forces 13 101 13 [1,8,0,0,5,11,7,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step314916 : Forces 13 101 13 [1,8,12,0,5,11,7,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step385284 : Forces 13 101 14 [1,8,0,12,5,11,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385285 : Forces 13 101 14 [1,8,13,12,5,11,7,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step385286 : Forces 13 101 14 [1,8,0,12,5,11,7,3,13,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step385287 : Forces 13 101 14 [1,8,0,12,5,11,7,3,0,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step314917 : Forces 13 101 13 [1,8,0,12,5,11,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385286⟩, step385287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314918 : Forces 13 101 13 [1,8,0,0,5,11,7,3,12,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290314714a3112c518828c2),(2,p 0x326292314814a3912c518828c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step314919 : Forces 13 101 13 [1,8,0,0,5,11,7,3,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step221766 : Forces 13 101 12 [1,8,0,0,5,11,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314916⟩, step314917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314918⟩, step314919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221767 : Forces 13 101 12 [1,8,0,0,5,0,7,3,11,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51ca92629134518828c2),(416,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step314920 : Forces 13 101 13 [1,8,0,0,5,0,7,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step385288 : Forces 13 101 14 [1,8,12,0,5,0,7,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422743 : Forces 13 101 15 [1,8,12,13,5,0,7,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422744 : Forces 13 101 15 [1,8,12,13,5,14,7,3,0,11,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step422745 : Forces 13 101 15 [1,8,12,13,5,0,7,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385289 : Forces 13 101 14 [1,8,12,13,5,0,7,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422744⟩, True.intro⟩, True.intro⟩, step422745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385290 : Forces 13 101 14 [1,8,12,0,5,13,7,3,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step385291 : Forces 13 101 14 [1,8,12,0,5,0,7,3,13,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step314921 : Forces 13 101 13 [1,8,12,0,5,0,7,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385289⟩, True.intro⟩, step385290⟩, True.intro⟩, True.intro⟩, step385291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314922 : Forces 13 101 13 [1,8,0,12,5,0,7,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step314923 : Forces 13 101 13 [1,8,0,0,5,12,7,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step314924 : Forces 13 101 13 [1,8,0,0,5,0,7,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221768 : Forces 13 101 12 [1,8,0,0,5,0,7,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314921⟩, step314922⟩, True.intro⟩, step314923⟩, True.intro⟩, True.intro⟩, step314924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143782 : Forces 13 101 11 [1,8,0,0,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221764⟩, step221765⟩, True.intro⟩, step221766⟩, True.intro⟩, True.intro⟩, step221767⟩, step221768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82982 : Forces 13 101 10 [1,8,0,0,5,0,7,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step143782
  decide +kernel

theorem step39828 : Forces 13 101 9 [1,8,0,0,5,0,7,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82982
  decide +kernel

theorem step82983 : Forces 13 101 10 [1,0,8,0,5,0,7,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step82984 : Forces 13 101 10 [1,9,8,0,5,0,7,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step82985 : Forces 13 101 10 [1,0,8,9,5,0,7,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418818c3162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step82986 : Forces 13 101 10 [1,0,8,0,5,9,7,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82987 : Forces 13 101 10 [1,0,8,0,5,0,7,3,9,0,4,2] [] Required := by
  refine priced 9998 [(278,p 0x19314918a40c51c99262911c83162882),(555,p 0x19314918a40c51c992628d1883162882),(834,p 0x318c10840a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step221769 : Forces 13 101 12 [1,0,8,0,5,0,7,3,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step422746 : Forces 13 101 15 [1,11,8,0,5,0,7,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422747 : Forces 13 101 15 [1,11,8,14,5,0,7,3,0,9,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step422748 : Forces 13 101 15 [1,11,8,0,5,14,7,3,0,9,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step422749 : Forces 13 101 15 [1,11,8,0,5,0,7,3,14,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step385292 : Forces 13 101 14 [1,11,8,0,5,0,7,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422747⟩, True.intro⟩, step422748⟩, True.intro⟩, True.intro⟩, step422749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314925 : Forces 13 101 13 [1,11,8,0,5,0,7,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385292
  decide +kernel

theorem step221770 : Forces 13 101 12 [1,11,8,0,5,0,7,3,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step314925
  decide +kernel

theorem step221771 : Forces 13 101 12 [1,0,8,11,5,0,7,3,0,9,4,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step221772 : Forces 13 101 12 [1,0,8,0,5,11,7,3,0,9,4,2] [] Required := by
  refine priced 10005 [(455,p 0x64c4a0624e29261292912083162882),(454,p 0x992940b10830e1882),(1136,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step221773 : Forces 13 101 12 [1,0,8,0,5,0,7,3,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step143783 : Forces 13 101 11 [1,0,8,0,5,0,7,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step221769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221770⟩, True.intro⟩, step221771⟩, True.intro⟩, step221772⟩, True.intro⟩, True.intro⟩, step221773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82988 : Forces 13 101 10 [1,0,8,0,5,0,7,3,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step143783
  decide +kernel

theorem step39829 : Forces 13 101 9 [1,0,8,0,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82984⟩, True.intro⟩, step82985⟩, True.intro⟩, step82986⟩, True.intro⟩, True.intro⟩, step82987⟩, step82988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39830 : Forces 13 101 9 [1,0,0,8,5,0,7,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step39831 : Forces 13 101 9 [1,0,0,0,5,8,7,3,0,0,4,2] [] Required := by
  refine priced 10002 [(139,p 0x32c98940c49c624c3125269a24082),(87,p 0x32c98940c49c624c31252689a3082),(139,p 0x32c98940b49c4a4c25252689a3082),(102,p 0xca64a5025271a38e1882),(1263,p 0x65325281638e1882),(102,p 0x65325281638a1082),(66,p 0x264a5010840a1082)] ?_
  decide +kernel

theorem step39832 : Forces 13 101 9 [1,0,0,0,5,0,7,3,8,0,4,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step39833 : Forces 13 101 9 [1,0,0,0,5,0,7,3,0,8,4,2] [] Required := by
  refine priced 9998 [(714,p 0x19312818939324c5226962882),(1429,p 0x18c61238a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step17969 : Forces 13 101 8 [1,0,0,0,5,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39828⟩, step39829⟩, step39830⟩, True.intro⟩, step39831⟩, True.intro⟩, True.intro⟩, step39832⟩, step39833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17970 : Forces 13 101 8 [1,0,0,0,5,0,0,3,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step39834 : Forces 13 101 9 [1,0,0,0,5,0,0,3,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step143784 : Forces 13 101 11 [1,8,0,0,5,0,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step143785 : Forces 13 101 11 [1,8,10,0,5,0,0,3,0,7,4,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step314926 : Forces 13 101 13 [1,8,0,10,5,0,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step314927 : Forces 13 101 13 [1,8,12,10,5,0,0,3,0,7,4,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step422750 : Forces 13 101 15 [1,8,0,10,5,12,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447833 : Forces 13 101 17 [1,8,14,10,5,12,0,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447834 : Forces 13 101 17 [1,8,14,10,5,12,16,3,0,7,4,2] [] Required := by
  refine collision 0 4 4 7 33 ?_
  decide +kernel

theorem step447835 : Forces 13 101 17 [1,8,14,10,5,12,0,3,16,7,4,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step440482 : Forces 13 101 16 [1,8,14,10,5,12,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447834⟩, True.intro⟩, step447835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422751 : Forces 13 101 15 [1,8,14,10,5,12,0,3,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step440482
  decide +kernel

theorem step422752 : Forces 13 101 15 [1,8,0,10,5,12,14,3,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422753 : Forces 13 101 15 [1,8,0,10,5,12,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step385293 : Forces 13 101 14 [1,8,0,10,5,12,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422752⟩, True.intro⟩, step422753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314928 : Forces 13 101 13 [1,8,0,10,5,12,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385293
  decide +kernel

theorem step314929 : Forces 13 101 13 [1,8,0,10,5,0,12,3,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step314930 : Forces 13 101 13 [1,8,0,10,5,0,0,3,12,7,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step221774 : Forces 13 101 12 [1,8,0,10,5,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step314926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314927⟩, True.intro⟩, True.intro⟩, step314928⟩, step314929⟩, True.intro⟩, step314930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143786 : Forces 13 101 11 [1,8,0,10,5,0,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221774
  decide +kernel

theorem step314931 : Forces 13 101 13 [1,8,0,0,5,10,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step422754 : Forces 13 101 15 [1,8,12,0,5,10,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447836 : Forces 13 101 17 [1,8,12,14,5,10,0,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447837 : Forces 13 101 17 [1,8,12,14,5,10,16,3,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step447838 : Forces 13 101 17 [1,8,12,14,5,10,0,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440483 : Forces 13 101 16 [1,8,12,14,5,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447837⟩, True.intro⟩, step447838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422755 : Forces 13 101 15 [1,8,12,14,5,10,0,3,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step440483
  decide +kernel

theorem step447839 : Forces 13 101 17 [1,8,12,0,5,10,14,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447840 : Forces 13 101 17 [1,8,12,16,5,10,14,3,0,7,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step447841 : Forces 13 101 17 [1,8,12,0,5,10,14,3,16,7,4,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step440484 : Forces 13 101 16 [1,8,12,0,5,10,14,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422756 : Forces 13 101 15 [1,8,12,0,5,10,14,3,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step440484
  decide +kernel

theorem step422757 : Forces 13 101 15 [1,8,12,0,5,10,0,3,14,7,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step385294 : Forces 13 101 14 [1,8,12,0,5,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422755⟩, True.intro⟩, True.intro⟩, step422756⟩, True.intro⟩, step422757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314932 : Forces 13 101 13 [1,8,12,0,5,10,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385294
  decide +kernel

theorem step422758 : Forces 13 101 15 [1,8,0,12,5,10,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447842 : Forces 13 101 17 [1,8,14,12,5,10,0,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447843 : Forces 13 101 17 [1,8,14,12,5,10,16,3,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step447844 : Forces 13 101 17 [1,8,14,12,5,10,0,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step440485 : Forces 13 101 16 [1,8,14,12,5,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447843⟩, True.intro⟩, step447844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422759 : Forces 13 101 15 [1,8,14,12,5,10,0,3,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step440485
  decide +kernel

theorem step422760 : Forces 13 101 15 [1,8,0,12,5,10,14,3,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step422761 : Forces 13 101 15 [1,8,0,12,5,10,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step385295 : Forces 13 101 14 [1,8,0,12,5,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422760⟩, True.intro⟩, step422761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314933 : Forces 13 101 13 [1,8,0,12,5,10,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385295
  decide +kernel

theorem step314934 : Forces 13 101 13 [1,8,0,0,5,10,12,3,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step314935 : Forces 13 101 13 [1,8,0,0,5,10,0,3,12,7,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step221775 : Forces 13 101 12 [1,8,0,0,5,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step314931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314932⟩, step314933⟩, True.intro⟩, True.intro⟩, step314934⟩, True.intro⟩, step314935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143787 : Forces 13 101 11 [1,8,0,0,5,10,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221775
  decide +kernel

theorem step143788 : Forces 13 101 11 [1,8,0,0,5,0,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143789 : Forces 13 101 11 [1,8,0,0,5,0,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82989 : Forces 13 101 10 [1,8,0,0,5,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143785⟩, step143786⟩, True.intro⟩, step143787⟩, step143788⟩, True.intro⟩, step143789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39835 : Forces 13 101 9 [1,8,0,0,5,0,0,3,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step82989
  decide +kernel

theorem step82990 : Forces 13 101 10 [1,0,8,0,5,0,0,3,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82991 : Forces 13 101 10 [1,9,8,0,5,0,0,3,0,7,4,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step82992 : Forces 13 101 10 [1,0,8,9,5,0,0,3,0,7,4,2] [] Required := by
  refine priced 10000 [(1071,p 0xc989413448314318818c3162882),(358,p 0x4a5244d18c50e1882),(714,p 0x318c)] ?_
  decide +kernel

theorem step143790 : Forces 13 101 11 [1,0,8,0,5,9,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143791 : Forces 13 101 11 [1,10,8,0,5,9,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143792 : Forces 13 101 11 [1,0,8,10,5,9,0,3,0,7,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143793 : Forces 13 101 11 [1,0,8,0,5,9,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143794 : Forces 13 101 11 [1,0,8,0,5,9,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82993 : Forces 13 101 10 [1,0,8,0,5,9,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143791⟩, True.intro⟩, step143792⟩, True.intro⟩, True.intro⟩, step143793⟩, True.intro⟩, step143794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143795 : Forces 13 101 11 [1,0,8,0,5,0,9,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step143796 : Forces 13 101 11 [1,10,8,0,5,0,9,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143797 : Forces 13 101 11 [1,0,8,10,5,0,9,3,0,7,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60a1082),(1428,p 0xa1082)] ?_
  decide +kernel

theorem step143798 : Forces 13 101 11 [1,0,8,0,5,10,9,3,0,7,4,2] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0624e29261292912083162882),(556,p 0x19312812938d14830e1882),(2555,p 0x10840a1082)] ?_
  decide +kernel

theorem step143799 : Forces 13 101 11 [1,0,8,0,5,0,9,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82994 : Forces 13 101 10 [1,0,8,0,5,0,9,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143796⟩, True.intro⟩, step143797⟩, True.intro⟩, step143798⟩, True.intro⟩, True.intro⟩, step143799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82995 : Forces 13 101 10 [1,0,8,0,5,0,0,3,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39836 : Forces 13 101 9 [1,0,8,0,5,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step82990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82991⟩, True.intro⟩, step82992⟩, True.intro⟩, step82993⟩, step82994⟩, True.intro⟩, step82995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39837 : Forces 13 101 9 [1,0,0,8,5,0,0,3,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step39838 : Forces 13 101 9 [1,0,0,0,5,8,0,3,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step39839 : Forces 13 101 9 [1,0,0,0,5,0,8,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39840 : Forces 13 101 9 [1,0,0,0,5,0,0,3,8,7,4,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17971 : Forces 13 101 8 [1,0,0,0,5,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step39834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39835⟩, step39836⟩, step39837⟩, True.intro⟩, step39838⟩, step39839⟩, True.intro⟩, step39840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17972 : Forces 13 101 8 [1,0,0,0,0,5,0,3,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

end Pure13L101
