import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46918 : Forces 13 101 9 [3,1,0,0,6,0,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46919 : Forces 13 101 9 [3,1,8,0,6,0,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161094 : Forces 13 101 11 [3,1,0,8,6,0,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step161095 : Forces 13 101 11 [3,1,10,8,6,0,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step245923 : Forces 13 101 12 [3,1,0,8,6,10,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245924 : Forces 13 101 12 [3,1,11,8,6,10,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step341946 : Forces 13 101 13 [3,1,0,8,6,10,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341947 : Forces 13 101 13 [3,1,12,8,6,10,11,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step341948 : Forces 13 101 13 [3,1,0,8,6,10,11,12,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341949 : Forces 13 101 13 [3,1,0,8,6,10,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245925 : Forces 13 101 12 [3,1,0,8,6,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341948⟩, True.intro⟩, step341949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245926 : Forces 13 101 12 [3,1,0,8,6,10,0,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245927 : Forces 13 101 12 [3,1,0,8,6,10,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161096 : Forces 13 101 11 [3,1,0,8,6,10,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245925⟩, step245926⟩, True.intro⟩, step245927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245928 : Forces 13 101 12 [3,1,0,8,6,0,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step245929 : Forces 13 101 12 [3,1,11,8,6,0,10,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step341950 : Forces 13 101 13 [3,1,0,8,6,11,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341951 : Forces 13 101 13 [3,1,12,8,6,11,10,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step341952 : Forces 13 101 13 [3,1,0,8,6,11,10,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341953 : Forces 13 101 13 [3,1,0,8,6,11,10,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step245930 : Forces 13 101 12 [3,1,0,8,6,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341952⟩, True.intro⟩, step341953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245931 : Forces 13 101 12 [3,1,0,8,6,0,10,11,5,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step341954 : Forces 13 101 13 [3,1,0,8,6,0,10,0,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step341955 : Forces 13 101 13 [3,1,12,8,6,0,10,0,5,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step341956 : Forces 13 101 13 [3,1,0,8,6,12,10,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step341957 : Forces 13 101 13 [3,1,0,8,6,0,10,12,5,11,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245932 : Forces 13 101 12 [3,1,0,8,6,0,10,0,5,11,7,2] [] Required := by
  refine splitGap ?_ step341954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341955⟩, True.intro⟩, True.intro⟩, step341956⟩, True.intro⟩, step341957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161097 : Forces 13 101 11 [3,1,0,8,6,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245929⟩, True.intro⟩, True.intro⟩, step245930⟩, True.intro⟩, step245931⟩, True.intro⟩, step245932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161098 : Forces 13 101 11 [3,1,0,8,6,0,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245933 : Forces 13 101 12 [3,1,0,8,6,0,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step245934 : Forces 13 101 12 [3,1,11,8,6,0,0,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step245935 : Forces 13 101 12 [3,1,0,8,6,11,0,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step245936 : Forces 13 101 12 [3,1,0,8,6,0,11,0,5,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2)] ?_
  decide +kernel

theorem step245937 : Forces 13 101 12 [3,1,0,8,6,0,0,11,5,10,7,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step161099 : Forces 13 101 11 [3,1,0,8,6,0,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step245933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245934⟩, True.intro⟩, True.intro⟩, step245935⟩, step245936⟩, step245937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96263 : Forces 13 101 10 [3,1,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161095⟩, True.intro⟩, True.intro⟩, step161096⟩, step161097⟩, step161098⟩, True.intro⟩, step161099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46920 : Forces 13 101 9 [3,1,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96263
  decide +kernel

theorem step161100 : Forces 13 101 11 [3,1,0,0,6,8,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step161101 : Forces 13 101 11 [3,1,10,0,6,8,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step245938 : Forces 13 101 12 [3,1,0,10,6,8,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245939 : Forces 13 101 12 [3,1,11,10,6,8,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step341958 : Forces 13 101 13 [3,1,0,10,6,8,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341959 : Forces 13 101 13 [3,1,12,10,6,8,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341960 : Forces 13 101 13 [3,1,0,10,6,8,11,12,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step341961 : Forces 13 101 13 [3,1,0,10,6,8,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245940 : Forces 13 101 12 [3,1,0,10,6,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341960⟩, True.intro⟩, step341961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245941 : Forces 13 101 12 [3,1,0,10,6,8,0,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245942 : Forces 13 101 12 [3,1,0,10,6,8,0,0,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161102 : Forces 13 101 11 [3,1,0,10,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245940⟩, step245941⟩, True.intro⟩, step245942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245943 : Forces 13 101 12 [3,1,0,0,6,8,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400329 : Forces 13 101 14 [3,1,11,0,6,8,10,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400330 : Forces 13 101 14 [3,1,11,13,6,8,10,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step400331 : Forces 13 101 14 [3,1,11,0,6,8,10,13,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step400332 : Forces 13 101 14 [3,1,11,0,6,8,10,0,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step341962 : Forces 13 101 13 [3,1,11,0,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400331⟩, True.intro⟩, step400332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245944 : Forces 13 101 12 [3,1,11,0,6,8,10,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step341962
  decide +kernel

theorem step341963 : Forces 13 101 13 [3,1,0,11,6,8,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341964 : Forces 13 101 13 [3,1,12,11,6,8,10,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step341965 : Forces 13 101 13 [3,1,0,11,6,8,10,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341966 : Forces 13 101 13 [3,1,0,11,6,8,10,0,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step245945 : Forces 13 101 12 [3,1,0,11,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341965⟩, True.intro⟩, step341966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341967 : Forces 13 101 13 [3,1,0,0,6,8,10,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341968 : Forces 13 101 13 [3,1,12,0,6,8,10,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341969 : Forces 13 101 13 [3,1,0,12,6,8,10,11,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341970 : Forces 13 101 13 [3,1,0,0,6,8,10,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step245946 : Forces 13 101 12 [3,1,0,0,6,8,10,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step341967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341968⟩, step341969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245947 : Forces 13 101 12 [3,1,0,0,6,8,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step161103 : Forces 13 101 11 [3,1,0,0,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245944⟩, step245945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245946⟩, True.intro⟩, step245947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245948 : Forces 13 101 12 [3,1,0,0,6,8,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245949 : Forces 13 101 12 [3,1,11,0,6,8,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341971 : Forces 13 101 13 [3,1,0,11,6,8,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341972 : Forces 13 101 13 [3,1,12,11,6,8,0,10,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step341973 : Forces 13 101 13 [3,1,0,11,6,8,12,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step341974 : Forces 13 101 13 [3,1,0,11,6,8,0,10,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step245950 : Forces 13 101 12 [3,1,0,11,6,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step341971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341973⟩, True.intro⟩, True.intro⟩, step341974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341975 : Forces 13 101 13 [3,1,0,0,6,8,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step450468 : Forces 13 101 18 [3,1,12,0,6,8,11,10,5,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450469 : Forces 13 101 18 [3,1,12,17,6,8,11,10,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 29 ?_
  decide +kernel

theorem step450470 : Forces 13 101 18 [3,1,12,0,6,8,11,10,5,17,7,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step449066 : Forces 13 101 17 [3,1,12,0,6,8,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step450468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443818 : Forces 13 101 16 [3,1,12,0,6,8,11,10,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step449066
  decide +kernel

theorem step430729 : Forces 13 101 15 [3,1,12,0,6,8,11,10,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step443818
  decide +kernel

theorem step400333 : Forces 13 101 14 [3,1,12,0,6,8,11,10,5,0,7,2] [] Required := by
  refine advance 4 6 ?_ step430729
  decide +kernel

theorem step341976 : Forces 13 101 13 [3,1,12,0,6,8,11,10,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step400333
  decide +kernel

theorem step341977 : Forces 13 101 13 [3,1,0,12,6,8,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step341978 : Forces 13 101 13 [3,1,0,0,6,8,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step245951 : Forces 13 101 12 [3,1,0,0,6,8,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step341975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341976⟩, step341977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341979 : Forces 13 101 13 [3,1,0,0,6,8,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341980 : Forces 13 101 13 [3,1,12,0,6,8,0,10,5,11,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step341981 : Forces 13 101 13 [3,1,0,12,6,8,0,10,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step341982 : Forces 13 101 13 [3,1,0,0,6,8,12,10,5,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245952 : Forces 13 101 12 [3,1,0,0,6,8,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step341979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341980⟩, step341981⟩, True.intro⟩, True.intro⟩, step341982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161104 : Forces 13 101 11 [3,1,0,0,6,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step245948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245949⟩, step245950⟩, True.intro⟩, True.intro⟩, step245951⟩, True.intro⟩, True.intro⟩, step245952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161105 : Forces 13 101 11 [3,1,0,0,6,8,0,0,5,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step96264 : Forces 13 101 10 [3,1,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161101⟩, step161102⟩, True.intro⟩, True.intro⟩, step161103⟩, step161104⟩, True.intro⟩, step161105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46921 : Forces 13 101 9 [3,1,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96264
  decide +kernel

theorem step161106 : Forces 13 101 11 [3,1,0,0,6,0,8,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step341983 : Forces 13 101 13 [3,1,10,0,6,0,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step341984 : Forces 13 101 13 [3,1,10,12,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step400334 : Forces 13 101 14 [3,1,10,0,6,12,8,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400335 : Forces 13 101 14 [3,1,10,13,6,12,8,0,5,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e),(2857,p 0x4210)] ?_
  decide +kernel

theorem step400336 : Forces 13 101 14 [3,1,10,0,6,12,8,13,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step400337 : Forces 13 101 14 [3,1,10,0,6,12,8,0,5,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step341985 : Forces 13 101 13 [3,1,10,0,6,12,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400336⟩, True.intro⟩, step400337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400338 : Forces 13 101 14 [3,1,10,0,6,0,8,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step400339 : Forces 13 101 14 [3,1,10,13,6,0,8,12,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step443819 : Forces 13 101 16 [3,1,10,0,6,13,8,12,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443820 : Forces 13 101 16 [3,1,10,15,6,13,8,12,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443821 : Forces 13 101 16 [3,1,10,0,6,13,8,12,5,15,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step430730 : Forces 13 101 15 [3,1,10,0,6,13,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step443819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400340 : Forces 13 101 14 [3,1,10,0,6,13,8,12,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step430730
  decide +kernel

theorem step400341 : Forces 13 101 14 [3,1,10,0,6,0,8,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step341986 : Forces 13 101 13 [3,1,10,0,6,0,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400339⟩, True.intro⟩, step400340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341987 : Forces 13 101 13 [3,1,10,0,6,0,8,0,5,12,7,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step245953 : Forces 13 101 12 [3,1,10,0,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step341984⟩, True.intro⟩, step341985⟩, True.intro⟩, step341986⟩, True.intro⟩, step341987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161107 : Forces 13 101 11 [3,1,10,0,6,0,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step245953
  decide +kernel

theorem step245954 : Forces 13 101 12 [3,1,0,10,6,0,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step245955 : Forces 13 101 12 [3,1,11,10,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step341988 : Forces 13 101 13 [3,1,0,10,6,11,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341989 : Forces 13 101 13 [3,1,12,10,6,11,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341990 : Forces 13 101 13 [3,1,0,10,6,11,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341991 : Forces 13 101 13 [3,1,0,10,6,11,8,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245956 : Forces 13 101 12 [3,1,0,10,6,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341990⟩, True.intro⟩, step341991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245957 : Forces 13 101 12 [3,1,0,10,6,0,8,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245958 : Forces 13 101 12 [3,1,0,10,6,0,8,0,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161108 : Forces 13 101 11 [3,1,0,10,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245955⟩, True.intro⟩, True.intro⟩, step245956⟩, True.intro⟩, step245957⟩, True.intro⟩, step245958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245959 : Forces 13 101 12 [3,1,0,0,6,10,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400342 : Forces 13 101 14 [3,1,11,0,6,10,8,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400343 : Forces 13 101 14 [3,1,11,13,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step400344 : Forces 13 101 14 [3,1,11,0,6,10,8,13,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step400345 : Forces 13 101 14 [3,1,11,0,6,10,8,0,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step341992 : Forces 13 101 13 [3,1,11,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400344⟩, True.intro⟩, step400345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245960 : Forces 13 101 12 [3,1,11,0,6,10,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step341992
  decide +kernel

theorem step341993 : Forces 13 101 13 [3,1,0,11,6,10,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341994 : Forces 13 101 13 [3,1,12,11,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step341995 : Forces 13 101 13 [3,1,0,11,6,10,8,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341996 : Forces 13 101 13 [3,1,0,11,6,10,8,0,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step245961 : Forces 13 101 12 [3,1,0,11,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step341993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341995⟩, True.intro⟩, step341996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245962 : Forces 13 101 12 [3,1,0,0,6,10,8,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245963 : Forces 13 101 12 [3,1,0,0,6,10,8,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step161109 : Forces 13 101 11 [3,1,0,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step245959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245960⟩, step245961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245962⟩, True.intro⟩, step245963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245964 : Forces 13 101 12 [3,1,0,0,6,0,8,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245965 : Forces 13 101 12 [3,1,11,0,6,0,8,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341997 : Forces 13 101 13 [3,1,0,11,6,0,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341998 : Forces 13 101 13 [3,1,12,11,6,0,8,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step341999 : Forces 13 101 13 [3,1,0,11,6,12,8,10,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342000 : Forces 13 101 13 [3,1,0,11,6,0,8,10,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step245966 : Forces 13 101 12 [3,1,0,11,6,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step341997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341998⟩, True.intro⟩, True.intro⟩, step341999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342001 : Forces 13 101 13 [3,1,0,0,6,11,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step430731 : Forces 13 101 15 [3,1,12,0,6,11,8,10,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430732 : Forces 13 101 15 [3,1,12,14,6,11,8,10,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x64c5245290)] ?_
  decide +kernel

theorem step430733 : Forces 13 101 15 [3,1,12,0,6,11,8,10,5,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step400346 : Forces 13 101 14 [3,1,12,0,6,11,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step430731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342002 : Forces 13 101 13 [3,1,12,0,6,11,8,10,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step400346
  decide +kernel

theorem step342003 : Forces 13 101 13 [3,1,0,12,6,11,8,10,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342004 : Forces 13 101 13 [3,1,0,0,6,11,8,10,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step245967 : Forces 13 101 12 [3,1,0,0,6,11,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342002⟩, step342003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245968 : Forces 13 101 12 [3,1,0,0,6,0,8,10,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step161110 : Forces 13 101 11 [3,1,0,0,6,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step245964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245965⟩, step245966⟩, True.intro⟩, step245967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245969 : Forces 13 101 12 [3,1,0,0,6,0,8,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step245970 : Forces 13 101 12 [3,1,11,0,6,0,8,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step245971 : Forces 13 101 12 [3,1,0,11,6,0,8,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step245972 : Forces 13 101 12 [3,1,0,0,6,11,8,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step245973 : Forces 13 101 12 [3,1,0,0,6,0,8,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161111 : Forces 13 101 11 [3,1,0,0,6,0,8,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step245969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245970⟩, step245971⟩, True.intro⟩, step245972⟩, True.intro⟩, step245973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96265 : Forces 13 101 10 [3,1,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161107⟩, step161108⟩, True.intro⟩, step161109⟩, True.intro⟩, step161110⟩, True.intro⟩, step161111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46922 : Forces 13 101 9 [3,1,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96265
  decide +kernel

theorem step161112 : Forces 13 101 11 [3,1,0,0,6,0,0,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step161113 : Forces 13 101 11 [3,1,10,0,6,0,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step161114 : Forces 13 101 11 [3,1,0,10,6,0,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step245974 : Forces 13 101 12 [3,1,0,0,6,10,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245975 : Forces 13 101 12 [3,1,11,0,6,10,0,8,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step245976 : Forces 13 101 12 [3,1,0,11,6,10,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step245977 : Forces 13 101 12 [3,1,0,0,6,10,11,8,5,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step245978 : Forces 13 101 12 [3,1,0,0,6,10,0,8,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161115 : Forces 13 101 11 [3,1,0,0,6,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step245974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245975⟩, step245976⟩, True.intro⟩, True.intro⟩, step245977⟩, True.intro⟩, True.intro⟩, step245978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161116 : Forces 13 101 11 [3,1,0,0,6,0,10,8,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step161117 : Forces 13 101 11 [3,1,0,0,6,0,0,8,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96266 : Forces 13 101 10 [3,1,0,0,6,0,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step161112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161113⟩, step161114⟩, True.intro⟩, step161115⟩, step161116⟩, True.intro⟩, True.intro⟩, step161117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46923 : Forces 13 101 9 [3,1,0,0,6,0,0,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96266
  decide +kernel

theorem step46924 : Forces 13 101 9 [3,1,0,0,6,0,0,0,5,8,7,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20474 : Forces 13 101 8 [3,1,0,0,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step46918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46919⟩, step46920⟩, True.intro⟩, step46921⟩, step46922⟩, step46923⟩, True.intro⟩, step46924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20475 : Forces 13 101 8 [3,1,0,0,0,6,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20476 : Forces 13 101 8 [3,1,7,0,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 8 [(1,p 0xcb2629255324e61e68a41852082102),(1,p 0x32529444739c294a)] ?_
  decide +kernel

theorem step46925 : Forces 13 101 9 [3,1,0,7,0,6,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46926 : Forces 13 101 9 [3,1,8,7,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10001 [(423,p 0x65931492aa92730f1ca40c51862882942),(140,p 0xcb2629255320e61e3148),(423,p 0xcb252925511ce61a2948),(141,p 0xcb252924d11ce61a2948),(774,p 0x3262944d11ce61a2948),(71,p 0xc94a513447398294a),(563,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step46927 : Forces 13 101 9 [3,1,0,7,8,6,0,0,5,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46928 : Forces 13 101 9 [3,1,0,7,0,6,8,0,5,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46929 : Forces 13 101 9 [3,1,0,7,0,6,0,8,5,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46930 : Forces 13 101 9 [3,1,0,7,0,6,0,0,5,8,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step96267 : Forces 13 101 10 [3,1,0,7,0,6,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96268 : Forces 13 101 10 [3,1,9,7,0,6,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245979 : Forces 13 101 12 [3,1,0,7,9,6,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245980 : Forces 13 101 12 [3,1,11,7,9,6,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step342005 : Forces 13 101 13 [3,1,0,7,9,6,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342006 : Forces 13 101 13 [3,1,12,7,9,6,11,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step342007 : Forces 13 101 13 [3,1,0,7,9,6,11,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342008 : Forces 13 101 13 [3,1,0,7,9,6,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step245981 : Forces 13 101 12 [3,1,0,7,9,6,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342007⟩, True.intro⟩, step342008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245982 : Forces 13 101 12 [3,1,0,7,9,6,0,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245983 : Forces 13 101 12 [3,1,0,7,9,6,0,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161118 : Forces 13 101 11 [3,1,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245981⟩, step245982⟩, True.intro⟩, step245983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96269 : Forces 13 101 10 [3,1,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161118
  decide +kernel

theorem step245984 : Forces 13 101 12 [3,1,0,7,0,6,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step245985 : Forces 13 101 12 [3,1,11,7,0,6,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step342009 : Forces 13 101 13 [3,1,0,7,11,6,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342010 : Forces 13 101 13 [3,1,12,7,11,6,9,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step342011 : Forces 13 101 13 [3,1,0,7,11,6,9,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342012 : Forces 13 101 13 [3,1,0,7,11,6,9,0,5,12,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step245986 : Forces 13 101 12 [3,1,0,7,11,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342011⟩, True.intro⟩, step342012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342013 : Forces 13 101 13 [3,1,0,7,0,6,9,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342014 : Forces 13 101 13 [3,1,12,7,0,6,9,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342015 : Forces 13 101 13 [3,1,0,7,12,6,9,11,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step342016 : Forces 13 101 13 [3,1,0,7,0,6,9,11,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step245987 : Forces 13 101 12 [3,1,0,7,0,6,9,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step342013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342014⟩, True.intro⟩, step342015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245988 : Forces 13 101 12 [3,1,0,7,0,6,9,0,5,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step161119 : Forces 13 101 11 [3,1,0,7,0,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245985⟩, True.intro⟩, step245986⟩, True.intro⟩, True.intro⟩, step245987⟩, True.intro⟩, step245988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96270 : Forces 13 101 10 [3,1,0,7,0,6,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161119
  decide +kernel

theorem step245989 : Forces 13 101 12 [3,1,0,7,0,6,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245990 : Forces 13 101 12 [3,1,11,7,0,6,0,9,5,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step245991 : Forces 13 101 12 [3,1,0,7,11,6,0,9,5,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step342017 : Forces 13 101 13 [3,1,0,7,0,6,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342018 : Forces 13 101 13 [3,1,12,7,0,6,11,9,5,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step342019 : Forces 13 101 13 [3,1,0,7,12,6,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step342020 : Forces 13 101 13 [3,1,0,7,0,6,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step245992 : Forces 13 101 12 [3,1,0,7,0,6,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step342017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342018⟩, True.intro⟩, step342019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245993 : Forces 13 101 12 [3,1,0,7,0,6,0,9,5,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step161120 : Forces 13 101 11 [3,1,0,7,0,6,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step245989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245990⟩, True.intro⟩, step245991⟩, True.intro⟩, step245992⟩, True.intro⟩, True.intro⟩, step245993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96271 : Forces 13 101 10 [3,1,0,7,0,6,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161120
  decide +kernel

theorem step96272 : Forces 13 101 10 [3,1,0,7,0,6,0,0,5,9,8,2] [] Required := by
  refine priced 9999 [(385,p 0x65524e61e39482c518820c2),(384,p 0x55320e61e394824418820c2),(769,p 0x5531ce61e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step46931 : Forces 13 101 9 [3,1,0,7,0,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96268⟩, True.intro⟩, step96269⟩, True.intro⟩, step96270⟩, step96271⟩, True.intro⟩, step96272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20477 : Forces 13 101 8 [3,1,0,7,0,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46926⟩, True.intro⟩, step46927⟩, True.intro⟩, step46928⟩, step46929⟩, True.intro⟩, step46930⟩, step46931⟩, True.intro⟩
  decide +kernel

end Pure13L101
