import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63902 : Forces 13 101 10 [1,7,0,0,5,0,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step117922 : Forces 13 101 11 [1,7,9,0,5,0,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117923 : Forces 13 101 11 [1,7,9,10,5,0,0,3,0,0,2,4] [] Required := by
  refine priced 5001 [(513,p 0x65931282689062863103186),(128,p 0x3299294134483143188)] ?_
  decide +kernel

theorem step187995 : Forces 13 101 12 [1,7,9,0,5,10,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187996 : Forces 13 101 12 [1,7,9,11,5,10,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step275861 : Forces 13 101 13 [1,7,9,0,5,10,11,3,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step275862 : Forces 13 101 13 [1,7,9,12,5,10,11,3,0,0,2,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step275863 : Forces 13 101 13 [1,7,9,0,5,10,11,3,12,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275864 : Forces 13 101 13 [1,7,9,0,5,10,11,3,0,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step187997 : Forces 13 101 12 [1,7,9,0,5,10,11,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step275861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275863⟩, step275864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275865 : Forces 13 101 13 [1,7,9,0,5,10,0,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275866 : Forces 13 101 13 [1,7,9,12,5,10,0,3,11,0,2,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step275867 : Forces 13 101 13 [1,7,9,0,5,10,12,3,11,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step275868 : Forces 13 101 13 [1,7,9,0,5,10,0,3,11,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step187998 : Forces 13 101 12 [1,7,9,0,5,10,0,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275866⟩, True.intro⟩, True.intro⟩, step275867⟩, True.intro⟩, True.intro⟩, step275868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187999 : Forces 13 101 12 [1,7,9,0,5,10,0,3,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117924 : Forces 13 101 11 [1,7,9,0,5,10,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187996⟩, True.intro⟩, True.intro⟩, step187997⟩, True.intro⟩, step187998⟩, step187999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188000 : Forces 13 101 12 [1,7,9,0,5,0,10,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188001 : Forces 13 101 12 [1,7,9,11,5,0,10,3,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step188002 : Forces 13 101 12 [1,7,9,0,5,11,10,3,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188003 : Forces 13 101 12 [1,7,9,0,5,0,10,3,11,0,2,4] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520628e4c931478c41852082902),(312,p 0xc98a48c520528e4c931478c41852082902),(313,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step188004 : Forces 13 101 12 [1,7,9,0,5,0,10,3,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117925 : Forces 13 101 11 [1,7,9,0,5,0,10,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188001⟩, True.intro⟩, step188002⟩, True.intro⟩, True.intro⟩, step188003⟩, step188004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117926 : Forces 13 101 11 [1,7,9,0,5,0,0,3,10,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step117927 : Forces 13 101 11 [1,7,9,0,5,0,0,3,0,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63903 : Forces 13 101 10 [1,7,9,0,5,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117923⟩, True.intro⟩, step117924⟩, step117925⟩, True.intro⟩, step117926⟩, step117927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63904 : Forces 13 101 10 [1,7,0,9,5,0,0,3,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32c989417448314418834518828c2),(1,p 0x32c989413448314418834518828c2)] ?_
  decide +kernel

theorem step117928 : Forces 13 101 11 [1,7,0,0,5,9,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step188005 : Forces 13 101 12 [1,7,10,0,5,9,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188006 : Forces 13 101 12 [1,7,10,11,5,9,0,3,0,0,2,4] [] Required := by
  refine priced 9995 [(625,p 0x1964c4a0992730939441c8),(312,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step188007 : Forces 13 101 12 [1,7,10,0,5,9,11,3,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step188008 : Forces 13 101 12 [1,7,10,0,5,9,0,3,11,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188009 : Forces 13 101 12 [1,7,10,0,5,9,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117929 : Forces 13 101 11 [1,7,10,0,5,9,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188006⟩, True.intro⟩, True.intro⟩, step188007⟩, True.intro⟩, step188008⟩, step188009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117930 : Forces 13 101 11 [1,7,0,10,5,9,0,3,0,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step117931 : Forces 13 101 11 [1,7,0,0,5,9,10,3,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117932 : Forces 13 101 11 [1,7,0,0,5,9,0,3,10,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step188010 : Forces 13 101 12 [1,7,0,0,5,9,0,3,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step188011 : Forces 13 101 12 [1,7,11,0,5,9,0,3,0,10,2,4] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step188012 : Forces 13 101 12 [1,7,0,11,5,9,0,3,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step188013 : Forces 13 101 12 [1,7,0,0,5,9,11,3,0,10,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step188014 : Forces 13 101 12 [1,7,0,0,5,9,0,3,11,10,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step117933 : Forces 13 101 11 [1,7,0,0,5,9,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step188010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188011⟩, step188012⟩, True.intro⟩, True.intro⟩, step188013⟩, True.intro⟩, step188014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63905 : Forces 13 101 10 [1,7,0,0,5,9,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117929⟩, step117930⟩, True.intro⟩, True.intro⟩, step117931⟩, True.intro⟩, step117932⟩, step117933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117934 : Forces 13 101 11 [1,7,0,0,5,0,9,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step188015 : Forces 13 101 12 [1,7,10,0,5,0,9,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361415 : Forces 13 101 14 [1,7,10,11,5,0,9,3,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361416 : Forces 13 101 14 [1,7,10,11,5,13,9,3,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361417 : Forces 13 101 14 [1,7,10,11,5,0,9,3,13,0,2,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step361418 : Forces 13 101 14 [1,7,10,11,5,0,9,3,0,13,2,4] [] Required := by
  refine priced 2 [(1,p 0x1325281a318a)] ?_
  decide +kernel

theorem step275869 : Forces 13 101 13 [1,7,10,11,5,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step361415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361416⟩, True.intro⟩, True.intro⟩, step361417⟩, step361418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188016 : Forces 13 101 12 [1,7,10,11,5,0,9,3,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275869
  decide +kernel

theorem step361419 : Forces 13 101 14 [1,7,10,0,5,11,9,3,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step361420 : Forces 13 101 14 [1,7,10,13,5,11,9,3,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step361421 : Forces 13 101 14 [1,7,10,0,5,11,9,3,13,0,2,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step361422 : Forces 13 101 14 [1,7,10,0,5,11,9,3,0,13,2,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step275870 : Forces 13 101 13 [1,7,10,0,5,11,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step361419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361421⟩, step361422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188017 : Forces 13 101 12 [1,7,10,0,5,11,9,3,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275870
  decide +kernel

theorem step188018 : Forces 13 101 12 [1,7,10,0,5,0,9,3,11,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931488a41852082902)] ?_
  decide +kernel

theorem step188019 : Forces 13 101 12 [1,7,10,0,5,0,9,3,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117935 : Forces 13 101 11 [1,7,10,0,5,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188016⟩, True.intro⟩, step188017⟩, True.intro⟩, True.intro⟩, step188018⟩, step188019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188020 : Forces 13 101 12 [1,7,0,10,5,0,9,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361423 : Forces 13 101 14 [1,7,11,10,5,0,9,3,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361424 : Forces 13 101 14 [1,7,11,10,5,13,9,3,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step361425 : Forces 13 101 14 [1,7,11,10,5,0,9,3,13,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c83143988)] ?_
  decide +kernel

theorem step361426 : Forces 13 101 14 [1,7,11,10,5,0,9,3,0,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275871 : Forces 13 101 13 [1,7,11,10,5,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step361423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361424⟩, True.intro⟩, True.intro⟩, step361425⟩, step361426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188021 : Forces 13 101 12 [1,7,11,10,5,0,9,3,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275871
  decide +kernel

theorem step188022 : Forces 13 101 12 [1,7,0,10,5,11,9,3,0,0,2,4] [] Required := by
  refine priced 10004 [(870,p 0x32c98940a49c4a4c34518828c2),(217,p 0xca64a5024418820c2),(652,p 0x5294)] ?_
  decide +kernel

theorem step188023 : Forces 13 101 12 [1,7,0,10,5,0,9,3,11,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step188024 : Forces 13 101 12 [1,7,0,10,5,0,9,3,0,11,2,4] [] Required := by
  refine priced 9997 [(476,p 0x64c4a05a4e4c8314418834518828c2),(476,p 0x64c4a04a4e44831439882c518828c2),(953,p 0x631818c6)] ?_
  decide +kernel

theorem step117936 : Forces 13 101 11 [1,7,0,10,5,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188021⟩, True.intro⟩, True.intro⟩, step188022⟩, True.intro⟩, True.intro⟩, step188023⟩, step188024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117937 : Forces 13 101 11 [1,7,0,0,5,10,9,3,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117938 : Forces 13 101 11 [1,7,0,0,5,0,9,3,10,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117939 : Forces 13 101 11 [1,7,0,0,5,0,9,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63906 : Forces 13 101 10 [1,7,0,0,5,0,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117935⟩, step117936⟩, True.intro⟩, step117937⟩, True.intro⟩, True.intro⟩, step117938⟩, step117939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63907 : Forces 13 101 10 [1,7,0,0,5,0,0,3,9,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step117940 : Forces 13 101 11 [1,7,0,0,5,0,0,3,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step117941 : Forces 13 101 11 [1,7,10,0,5,0,0,3,0,9,2,4] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step117942 : Forces 13 101 11 [1,7,0,10,5,0,0,3,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step117943 : Forces 13 101 11 [1,7,0,0,5,10,0,3,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275872 : Forces 13 101 13 [1,7,0,0,5,0,10,3,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step275873 : Forces 13 101 13 [1,7,12,0,5,0,10,3,0,9,2,4] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step275874 : Forces 13 101 13 [1,7,0,12,5,0,10,3,0,9,2,4] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418834518828c2),(1539,p 0x631818c6)] ?_
  decide +kernel

theorem step275875 : Forces 13 101 13 [1,7,0,0,5,12,10,3,0,9,2,4] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step275876 : Forces 13 101 13 [1,7,0,0,5,0,10,3,12,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step188025 : Forces 13 101 12 [1,7,0,0,5,0,10,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step275872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275873⟩, step275874⟩, True.intro⟩, step275875⟩, True.intro⟩, True.intro⟩, step275876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117944 : Forces 13 101 11 [1,7,0,0,5,0,10,3,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step188025
  decide +kernel

theorem step117945 : Forces 13 101 11 [1,7,0,0,5,0,0,3,10,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step63908 : Forces 13 101 10 [1,7,0,0,5,0,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step117940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117941⟩, step117942⟩, True.intro⟩, step117943⟩, step117944⟩, True.intro⟩, step117945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30158 : Forces 13 101 9 [1,7,0,0,5,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63903⟩, step63904⟩, True.intro⟩, step63905⟩, step63906⟩, True.intro⟩, step63907⟩, step63908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13886 : Forces 13 101 8 [1,7,0,0,5,0,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30158
  decide +kernel

theorem step30159 : Forces 13 101 9 [1,0,7,0,5,0,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step117946 : Forces 13 101 11 [1,8,7,0,5,0,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117947 : Forces 13 101 11 [1,8,7,10,5,0,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step117948 : Forces 13 101 11 [1,8,7,0,5,10,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step188026 : Forces 13 101 12 [1,8,7,0,5,0,10,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188027 : Forces 13 101 12 [1,8,7,11,5,0,10,3,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step188028 : Forces 13 101 12 [1,8,7,0,5,11,10,3,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step188029 : Forces 13 101 12 [1,8,7,0,5,0,10,3,11,0,2,4] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520628e4c931478c41852082902),(312,p 0xc98a48c520528e4c931478c41852082902),(313,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step188030 : Forces 13 101 12 [1,8,7,0,5,0,10,3,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117949 : Forces 13 101 11 [1,8,7,0,5,0,10,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188027⟩, True.intro⟩, step188028⟩, True.intro⟩, True.intro⟩, step188029⟩, step188030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117950 : Forces 13 101 11 [1,8,7,0,5,0,0,3,10,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x19314918a4194c931468c41852082902),(667,p 0x19314918a4134c931468c41852082902)] ?_
  decide +kernel

theorem step117951 : Forces 13 101 11 [1,8,7,0,5,0,0,3,0,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63909 : Forces 13 101 10 [1,8,7,0,5,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117947⟩, True.intro⟩, step117948⟩, step117949⟩, True.intro⟩, step117950⟩, step117951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30160 : Forces 13 101 9 [1,8,7,0,5,0,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63909
  decide +kernel

theorem step30161 : Forces 13 101 9 [1,0,7,8,5,0,0,3,0,0,2,4] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step63910 : Forces 13 101 10 [1,0,7,0,5,8,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step188031 : Forces 13 101 12 [1,9,7,0,5,8,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188032 : Forces 13 101 12 [1,9,7,11,5,8,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step188033 : Forces 13 101 12 [1,9,7,0,5,8,11,3,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step188034 : Forces 13 101 12 [1,9,7,0,5,8,0,3,11,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41852082902),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step188035 : Forces 13 101 12 [1,9,7,0,5,8,0,3,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117952 : Forces 13 101 11 [1,9,7,0,5,8,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188032⟩, True.intro⟩, True.intro⟩, step188033⟩, True.intro⟩, step188034⟩, step188035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63911 : Forces 13 101 10 [1,9,7,0,5,8,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117952
  decide +kernel

theorem step63912 : Forces 13 101 10 [1,0,7,9,5,8,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63913 : Forces 13 101 10 [1,0,7,0,5,8,9,3,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63914 : Forces 13 101 10 [1,0,7,0,5,8,0,3,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step117953 : Forces 13 101 11 [1,0,7,0,5,8,0,3,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step117954 : Forces 13 101 11 [1,10,7,0,5,8,0,3,0,9,2,4] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step117955 : Forces 13 101 11 [1,0,7,10,5,8,0,3,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step117956 : Forces 13 101 11 [1,0,7,0,5,8,10,3,0,9,2,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step117957 : Forces 13 101 11 [1,0,7,0,5,8,0,3,10,9,2,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step63915 : Forces 13 101 10 [1,0,7,0,5,8,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step117953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117954⟩, True.intro⟩, step117955⟩, True.intro⟩, True.intro⟩, step117956⟩, True.intro⟩, step117957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30162 : Forces 13 101 9 [1,0,7,0,5,8,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63911⟩, True.intro⟩, step63912⟩, True.intro⟩, True.intro⟩, step63913⟩, True.intro⟩, step63914⟩, step63915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63916 : Forces 13 101 10 [1,0,7,0,5,0,8,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step275877 : Forces 13 101 13 [1,9,7,0,5,0,8,3,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step275878 : Forces 13 101 13 [1,9,7,12,5,0,8,3,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step275879 : Forces 13 101 13 [1,9,7,0,5,12,8,3,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step275880 : Forces 13 101 13 [1,9,7,0,5,0,8,3,12,0,2,4] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c931488c41852082902),(445,p 0xc98a48c5205a8e4c931488c41852082902),(222,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step361427 : Forces 13 101 14 [1,9,7,0,5,0,8,3,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step361428 : Forces 13 101 14 [1,9,7,13,5,0,8,3,0,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361429 : Forces 13 101 14 [1,9,7,0,5,13,8,3,0,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step361430 : Forces 13 101 14 [1,9,7,0,5,0,8,3,13,12,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step275881 : Forces 13 101 13 [1,9,7,0,5,0,8,3,0,12,2,4] [] Required := by
  refine splitGap ?_ step361427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361428⟩, True.intro⟩, step361429⟩, True.intro⟩, True.intro⟩, step361430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188036 : Forces 13 101 12 [1,9,7,0,5,0,8,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step275877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275878⟩, True.intro⟩, step275879⟩, True.intro⟩, True.intro⟩, step275880⟩, step275881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117958 : Forces 13 101 11 [1,9,7,0,5,0,8,3,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step188036
  decide +kernel

theorem step63917 : Forces 13 101 10 [1,9,7,0,5,0,8,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117958
  decide +kernel

theorem step63918 : Forces 13 101 10 [1,0,7,9,5,0,8,3,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63919 : Forces 13 101 10 [1,0,7,0,5,9,8,3,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63920 : Forces 13 101 10 [1,0,7,0,5,0,8,3,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63921 : Forces 13 101 10 [1,0,7,0,5,0,8,3,0,9,2,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step30163 : Forces 13 101 9 [1,0,7,0,5,0,8,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63917⟩, True.intro⟩, step63918⟩, True.intro⟩, step63919⟩, True.intro⟩, True.intro⟩, step63920⟩, step63921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30164 : Forces 13 101 9 [1,0,7,0,5,0,0,3,8,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step63922 : Forces 13 101 10 [1,0,7,0,5,0,0,3,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step63923 : Forces 13 101 10 [1,9,7,0,5,0,0,3,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63924 : Forces 13 101 10 [1,0,7,9,5,0,0,3,0,8,2,4] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step63925 : Forces 13 101 10 [1,0,7,0,5,9,0,3,0,8,2,4] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step63926 : Forces 13 101 10 [1,0,7,0,5,0,9,3,0,8,2,4] [] Required := by
  refine priced 9998 [(417,p 0xc98940c49c99062911883162882),(416,p 0xc98940b49c890628f1883162882),(417,p 0x318c10840a1082),(1250,p 0x18c60a1082)] ?_
  decide +kernel

theorem step63927 : Forces 13 101 10 [1,0,7,0,5,0,0,3,9,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30165 : Forces 13 101 9 [1,0,7,0,5,0,0,3,0,8,2,4] [] Required := by
  refine splitGap ?_ step63922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63923⟩, True.intro⟩, step63924⟩, True.intro⟩, step63925⟩, step63926⟩, True.intro⟩, step63927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13887 : Forces 13 101 8 [1,0,7,0,5,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30160⟩, True.intro⟩, step30161⟩, True.intro⟩, step30162⟩, step30163⟩, True.intro⟩, step30164⟩, step30165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13888 : Forces 13 101 8 [1,0,0,7,5,0,0,3,0,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x65931282e99062883106962882),(213,p 0x65931282699062883106962882),(212,p 0x65931282689062883105962882),(426,p 0x6592d282689062873105962882)] ?_
  decide +kernel

theorem step30166 : Forces 13 101 9 [1,0,0,0,5,7,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step117959 : Forces 13 101 11 [1,8,0,0,5,7,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step188037 : Forces 13 101 12 [1,8,10,0,5,7,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188038 : Forces 13 101 12 [1,8,10,11,5,7,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188039 : Forces 13 101 12 [1,8,10,0,5,7,11,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step188040 : Forces 13 101 12 [1,8,10,0,5,7,0,3,11,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41852082902),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step410144 : Forces 13 101 15 [1,8,10,0,5,7,0,3,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step410145 : Forces 13 101 15 [1,8,10,14,5,7,0,3,0,11,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step410146 : Forces 13 101 15 [1,8,10,0,5,7,14,3,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step410147 : Forces 13 101 15 [1,8,10,0,5,7,0,3,14,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361431 : Forces 13 101 14 [1,8,10,0,5,7,0,3,0,11,2,4] [] Required := by
  refine splitGap ?_ step410144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410145⟩, True.intro⟩, True.intro⟩, step410146⟩, True.intro⟩, step410147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275882 : Forces 13 101 13 [1,8,10,0,5,7,0,3,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361431
  decide +kernel

theorem step188041 : Forces 13 101 12 [1,8,10,0,5,7,0,3,0,11,2,4] [] Required := by
  refine advance 4 6 ?_ step275882
  decide +kernel

theorem step117960 : Forces 13 101 11 [1,8,10,0,5,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188038⟩, True.intro⟩, True.intro⟩, step188039⟩, True.intro⟩, step188040⟩, step188041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117961 : Forces 13 101 11 [1,8,0,10,5,7,0,3,0,0,2,4] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step117962 : Forces 13 101 11 [1,8,0,0,5,7,10,3,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117963 : Forces 13 101 11 [1,8,0,0,5,7,0,3,10,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step117964 : Forces 13 101 11 [1,8,0,0,5,7,0,3,0,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63928 : Forces 13 101 10 [1,8,0,0,5,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117960⟩, step117961⟩, True.intro⟩, True.intro⟩, step117962⟩, True.intro⟩, step117963⟩, step117964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30167 : Forces 13 101 9 [1,8,0,0,5,7,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63928
  decide +kernel

theorem step63929 : Forces 13 101 10 [1,0,8,0,5,7,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step188042 : Forces 13 101 12 [1,9,8,0,5,7,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188043 : Forces 13 101 12 [1,9,8,11,5,7,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188044 : Forces 13 101 12 [1,9,8,0,5,7,11,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step188045 : Forces 13 101 12 [1,9,8,0,5,7,0,3,11,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41852082902),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step188046 : Forces 13 101 12 [1,9,8,0,5,7,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117965 : Forces 13 101 11 [1,9,8,0,5,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188043⟩, True.intro⟩, True.intro⟩, step188044⟩, True.intro⟩, step188045⟩, step188046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63930 : Forces 13 101 10 [1,9,8,0,5,7,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117965
  decide +kernel

theorem step63931 : Forces 13 101 10 [1,0,8,9,5,7,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63932 : Forces 13 101 10 [1,0,8,0,5,7,9,3,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step63933 : Forces 13 101 10 [1,0,8,0,5,7,0,3,9,0,2,4] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step117966 : Forces 13 101 11 [1,0,8,0,5,7,0,3,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step117967 : Forces 13 101 11 [1,10,8,0,5,7,0,3,0,9,2,4] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step117968 : Forces 13 101 11 [1,0,8,10,5,7,0,3,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step117969 : Forces 13 101 11 [1,0,8,0,5,7,10,3,0,9,2,4] [] Required := by
  refine priced 9998 [(291,p 0x64c4a0624e312616929320831e3882),(132,p 0x64c4a0524e25261292911c831a3082),(1244,p 0x264a5014840e1882),(105,p 0x25290a1082)] ?_
  decide +kernel

theorem step117970 : Forces 13 101 11 [1,0,8,0,5,7,0,3,10,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step63934 : Forces 13 101 10 [1,0,8,0,5,7,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step117966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117967⟩, True.intro⟩, step117968⟩, True.intro⟩, True.intro⟩, step117969⟩, True.intro⟩, step117970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30168 : Forces 13 101 9 [1,0,8,0,5,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63930⟩, True.intro⟩, step63931⟩, True.intro⟩, True.intro⟩, step63932⟩, True.intro⟩, step63933⟩, step63934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30169 : Forces 13 101 9 [1,0,0,8,5,7,0,3,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30170 : Forces 13 101 9 [1,0,0,0,5,7,8,3,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30171 : Forces 13 101 9 [1,0,0,0,5,7,0,3,8,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step30172 : Forces 13 101 9 [1,0,0,0,5,7,0,3,0,8,2,4] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e51a6922082),(1111,p 0x20e71238a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step13889 : Forces 13 101 8 [1,0,0,0,5,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30167⟩, step30168⟩, step30169⟩, True.intro⟩, True.intro⟩, step30170⟩, True.intro⟩, step30171⟩, step30172⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
