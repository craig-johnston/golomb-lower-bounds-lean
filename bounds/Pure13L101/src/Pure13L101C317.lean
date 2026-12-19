import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step57718 : Forces 13 101 10 [1,5,0,0,0,2,0,0,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57719 : Forces 13 101 10 [1,5,9,0,0,2,0,0,0,8,3,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step57720 : Forces 13 101 10 [1,5,0,9,0,2,0,0,0,8,3,4] [] Required := by
  refine priced 10002 [(1429,p 0x1955120e61e314824418820c2),(1428,p 0x9a278e730629418c6)] ?_
  decide +kernel

theorem step57721 : Forces 13 101 10 [1,5,0,0,9,2,0,0,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step57722 : Forces 13 101 10 [1,5,0,0,0,2,9,0,0,8,3,4] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step110013 : Forces 13 101 11 [1,5,0,0,0,2,0,9,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110014 : Forces 13 101 11 [1,5,10,0,0,2,0,9,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step264868 : Forces 13 101 13 [1,5,0,10,0,2,0,9,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264869 : Forces 13 101 13 [1,5,12,10,0,2,0,9,0,8,3,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e3148)] ?_
  decide +kernel

theorem step354841 : Forces 13 101 14 [1,5,0,10,12,2,0,9,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354842 : Forces 13 101 14 [1,5,13,10,12,2,0,9,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x25291e39cc),(1,p 0x4a52)] ?_
  decide +kernel

theorem step354843 : Forces 13 101 14 [1,5,0,10,12,2,13,9,0,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step354844 : Forces 13 101 14 [1,5,0,10,12,2,0,9,13,8,3,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step264870 : Forces 13 101 13 [1,5,0,10,12,2,0,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step354841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354843⟩, True.intro⟩, step354844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354845 : Forces 13 101 14 [1,5,0,10,0,2,12,9,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354846 : Forces 13 101 14 [1,5,13,10,0,2,12,9,0,8,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step354847 : Forces 13 101 14 [1,5,0,10,13,2,12,9,0,8,3,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step354848 : Forces 13 101 14 [1,5,0,10,0,2,12,9,13,8,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step264871 : Forces 13 101 13 [1,5,0,10,0,2,12,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step354845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354846⟩, True.intro⟩, step354847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264872 : Forces 13 101 13 [1,5,0,10,0,2,0,9,12,8,3,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step176935 : Forces 13 101 12 [1,5,0,10,0,2,0,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step264868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264869⟩, True.intro⟩, step264870⟩, True.intro⟩, step264871⟩, True.intro⟩, step264872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110015 : Forces 13 101 11 [1,5,0,10,0,2,0,9,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step176935
  decide +kernel

theorem step110016 : Forces 13 101 11 [1,5,0,0,10,2,0,9,0,8,3,4] [] Required := by
  refine priced 10000 [(1111,p 0xc96941120e60e728d24418820c2),(556,p 0x94a478e73091c318818c2),(1666,p 0x12948f1ce61218c6),(1111,p 0x2108)] ?_
  decide +kernel

theorem step110017 : Forces 13 101 11 [1,5,0,0,0,2,10,9,0,8,3,4] [] Required := by
  refine priced 10001 [(1667,p 0x2e4a503491c318818c2),(1666,p 0x4a523491c318818c2),(1667,p 0x25291a2108),(5000,p 0x2108)] ?_
  decide +kernel

theorem step110018 : Forces 13 101 11 [1,5,0,0,0,2,0,9,10,8,3,4] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step57723 : Forces 13 101 10 [1,5,0,0,0,2,0,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step110013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110014⟩, step110015⟩, step110016⟩, True.intro⟩, step110017⟩, True.intro⟩, step110018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57724 : Forces 13 101 10 [1,5,0,0,0,2,0,0,9,8,3,4] [] Required := by
  refine priced 99 [(5,p 0xca641cc3cd24418820c2),(7,p 0x9a641cc3cd24418820c2),(3,p 0x9a241cc3cd1c318818c2),(6,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26373 : Forces 13 101 9 [1,5,0,0,0,2,0,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step57718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57719⟩, step57720⟩, step57721⟩, True.intro⟩, step57722⟩, step57723⟩, step57724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5199 : Forces 13 101 7 [1,0,5,0,0,2,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step5200 : Forces 13 101 7 [1,6,5,0,0,2,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5201 : Forces 13 101 7 [1,0,5,6,0,2,0,0,0,0,3,4] [] Required := by
  refine priced 10002 [(15,p 0x65965324e62241481ca31a3082),(122,p 0x6595d324e62239481ca3122082),(638,p 0x6595d324e61e314818a3122082),(106,p 0x6594d320e61e314814a3122082),(304,p 0x6574d120e61e314814a3122082),(107,p 0x32ba6890730f18a4122082),(365,p 0x329a6890730d14a4122082)] ?_
  decide +kernel

theorem step5202 : Forces 13 101 7 [1,0,5,0,6,2,0,0,0,0,3,4] [] Required := by
  refine priced 10001 [(381,p 0x65965524e612728f1c831a3082),(190,p 0x65965324e612728f18831a3082),(239,p 0x65965324e610728d1883122082),(47,p 0x65955120e610728d18830e1882),(667,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step5203 : Forces 13 101 7 [1,0,5,0,0,2,6,0,0,0,3,4] [] Required := by
  refine priced 10000 [(83,p 0x65954941c4a0c44d1883122082),(661,p 0x6594c941c4a0c44d1883122082),(82,p 0x6594c941c4a0c44d1083122082),(248,p 0x6594c941c420c3cd1083122082),(83,p 0x6594c941c420c3cb1083122082),(165,p 0x6574c841c420c3c91083122082),(331,p 0x6574c841c420c3c910830e1882),(165,p 0x65344841c420c3c910830e1882)] ?_
  decide +kernel

theorem step26374 : Forces 13 101 9 [1,0,5,0,0,2,0,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step110019 : Forces 13 101 11 [1,8,5,0,0,2,0,6,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110020 : Forces 13 101 11 [1,8,5,10,0,2,0,6,0,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110021 : Forces 13 101 11 [1,8,5,0,10,2,0,6,0,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0992730839468c41862083102),(1,p 0x32992941120e6122106),(2,p 0xba64a503c73982108)] ?_
  decide +kernel

theorem step110022 : Forces 13 101 11 [1,8,5,0,0,2,10,6,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step110023 : Forces 13 101 11 [1,8,5,0,0,2,0,6,10,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step110024 : Forces 13 101 11 [1,8,5,0,0,2,0,6,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step57725 : Forces 13 101 10 [1,8,5,0,0,2,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step110019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110020⟩, step110021⟩, True.intro⟩, step110022⟩, True.intro⟩, step110023⟩, step110024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26375 : Forces 13 101 9 [1,8,5,0,0,2,0,6,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step57725
  decide +kernel

theorem step26376 : Forces 13 101 9 [1,0,5,8,0,2,0,6,0,0,3,4] [] Required := by
  refine priced 10002 [(66,p 0x32c98941930e626414820a31a3082),(33,p 0x32c98941324e62241481ca31a3082),(792,p 0x32c96941324e61e314818a3122082),(710,p 0x194c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step57726 : Forces 13 101 10 [1,0,5,0,8,2,0,6,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step57727 : Forces 13 101 10 [1,9,5,0,8,2,0,6,0,0,3,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57728 : Forces 13 101 10 [1,0,5,9,8,2,0,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step57729 : Forces 13 101 10 [1,0,5,0,8,2,9,6,0,0,3,4] [] Required := by
  refine priced 10001 [(763,p 0x1964c4a04a4e252612928f1883162882),(254,p 0x32b94940d14830e1882),(169,p 0xca64a5014840e1882),(1102,p 0x294a0a1082)] ?_
  decide +kernel

theorem step57730 : Forces 13 101 10 [1,0,5,0,8,2,0,6,9,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step57731 : Forces 13 101 10 [1,0,5,0,8,2,0,6,0,9,3,4] [] Required := by
  refine priced 10002 [(455,p 0xc98941324e610728d1883122082),(519,p 0xc96941120e610728d1883122082),(390,p 0xa92941120e60e728d10830e1882),(649,p 0x25291e39cc10840e1882)] ?_
  decide +kernel

theorem step26377 : Forces 13 101 9 [1,0,5,0,8,2,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step57726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57727⟩, True.intro⟩, step57728⟩, True.intro⟩, True.intro⟩, step57729⟩, True.intro⟩, step57730⟩, step57731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26378 : Forces 13 101 9 [1,0,5,0,0,2,8,6,0,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x32c96940949c4a4c44f1883122082),(1,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step26379 : Forces 13 101 9 [1,0,5,0,0,2,0,6,8,0,3,4] [] Required := by
  refine priced 10000 [(417,p 0x32629231482649cc4cd1883122082),(416,p 0x3262922d482649cc44d1883122082),(417,p 0x32629229482649cc3cd1883122082)] ?_
  decide +kernel

theorem step26380 : Forces 13 101 9 [1,0,5,0,0,2,0,6,0,8,3,4] [] Required := by
  refine priced 10002 [(175,p 0x1931282641cc44f1883122082),(614,p 0x1931282641cc44d1883122082),(176,p 0x1725282241cc44d1883122082),(570,p 0x1525282241cc34910830e1882),(483,p 0x25291e39cc34910830e1882)] ?_
  decide +kernel

theorem step11995 : Forces 13 101 8 [1,0,5,0,0,2,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step26374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26375⟩, True.intro⟩, step26376⟩, step26377⟩, True.intro⟩, step26378⟩, True.intro⟩, step26379⟩, step26380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5204 : Forces 13 101 7 [1,0,5,0,0,2,0,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11995
  decide +kernel

theorem step26381 : Forces 13 101 9 [1,0,5,0,0,2,0,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step110025 : Forces 13 101 11 [1,8,5,0,0,2,0,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step110026 : Forces 13 101 11 [1,8,5,10,0,2,0,0,6,0,3,4] [] Required := by
  refine priced 5000 [(128,p 0x1931493299273111ca40c51862883142),(385,p 0x64c524ba649cc3c62903146),(128,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step176936 : Forces 13 101 12 [1,8,5,0,10,2,0,0,6,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176937 : Forces 13 101 12 [1,8,5,11,10,2,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step176938 : Forces 13 101 12 [1,8,5,0,10,2,11,0,6,0,3,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step176939 : Forces 13 101 12 [1,8,5,0,10,2,0,11,6,0,3,4] [] Required := by
  refine priced 10003 [(488,p 0xc98a48c520992730939478c41862083102),(244,p 0xc98a48c520992730739468c41842082102),(1707,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step176940 : Forces 13 101 12 [1,8,5,0,10,2,0,0,6,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step110027 : Forces 13 101 11 [1,8,5,0,10,2,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step176936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176937⟩, True.intro⟩, True.intro⟩, step176938⟩, step176939⟩, True.intro⟩, step176940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110028 : Forces 13 101 11 [1,8,5,0,0,2,10,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step110029 : Forces 13 101 11 [1,8,5,0,0,2,0,10,6,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step110030 : Forces 13 101 11 [1,8,5,0,0,2,0,0,6,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step57732 : Forces 13 101 10 [1,8,5,0,0,2,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step110025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110026⟩, step110027⟩, True.intro⟩, step110028⟩, step110029⟩, True.intro⟩, step110030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26382 : Forces 13 101 9 [1,8,5,0,0,2,0,0,6,0,3,4] [] Required := by
  refine advance 0 2 ?_ step57732
  decide +kernel

theorem step26383 : Forces 13 101 9 [1,0,5,8,0,2,0,0,6,0,3,4] [] Required := by
  refine priced 10000 [(108,p 0x32629265324e61e394818a31a3082),(322,p 0x3262925d324e61e394818a3122082),(215,p 0x3262925d324e61e314818a3122082),(323,p 0x3262924d324e61e314818a3122082),(107,p 0x3262924d324e61a314818a3122082),(430,p 0x192d4926990730d18a4122082)] ?_
  decide +kernel

theorem step57733 : Forces 13 101 10 [1,0,5,0,8,2,0,0,6,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step57734 : Forces 13 101 10 [1,9,5,0,8,2,0,0,6,0,3,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57735 : Forces 13 101 10 [1,0,5,9,8,2,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step57736 : Forces 13 101 10 [1,0,5,0,8,2,9,0,6,0,3,4] [] Required := by
  refine priced 10000 [(217,p 0x193149325a0e250612828f1c831a3082),(218,p 0x19314932520e250612828f1c831a3082),(217,p 0x19314932520e250612828f1c83162882),(652,p 0x192d4926420e14840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step57737 : Forces 13 101 10 [1,0,5,0,8,2,0,9,6,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step57738 : Forces 13 101 10 [1,0,5,0,8,2,0,0,6,9,3,4] [] Required := by
  refine priced 10001 [(1071,p 0x55120e610728d18830e1882),(715,p 0x4d11ce60e728d14830e1882),(714,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step26384 : Forces 13 101 9 [1,0,5,0,8,2,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step57733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57734⟩, True.intro⟩, step57735⟩, True.intro⟩, True.intro⟩, step57736⟩, step57737⟩, True.intro⟩, step57738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26385 : Forces 13 101 9 [1,0,5,0,0,2,8,0,6,0,3,4] [] Required := by
  refine priced 10002 [(417,p 0x32629254941c4a0c44d1883122082),(833,p 0x3262924c941c4a0c3cd1483122082),(417,p 0x325a924c841c420c3c910830e1882),(208,p 0x18a50a1082),(208,p 0xa1082)] ?_
  decide +kernel

theorem step26386 : Forces 13 101 9 [1,0,5,0,0,2,0,8,6,0,3,4] [] Required := by
  refine priced 10000 [(417,p 0x32629231482649cc4cd1883122082),(416,p 0x3262922d482649cc44d1883122082),(417,p 0x32629229482649cc3cd1883122082)] ?_
  decide +kernel

theorem step26387 : Forces 13 101 9 [1,0,5,0,0,2,0,0,6,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step11996 : Forces 13 101 8 [1,0,5,0,0,2,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step26381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26382⟩, True.intro⟩, step26383⟩, step26384⟩, True.intro⟩, step26385⟩, step26386⟩, True.intro⟩, step26387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5205 : Forces 13 101 7 [1,0,5,0,0,2,0,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11996
  decide +kernel

theorem step5206 : Forces 13 101 7 [1,0,5,0,0,2,0,0,0,6,3,4] [] Required := by
  refine priced 10000 [(417,p 0x32ca649cc44f1883122082),(416,p 0x32ca241cc3cd1883122082),(417,p 0x2e9a241cc3cb10830e1882),(208,p 0x268a241cc34910830e1882),(625,p 0x2689e39cc34910830e1882)] ?_
  decide +kernel

theorem step1953 : Forces 13 101 6 [1,0,5,0,0,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step5199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5200⟩, True.intro⟩, step5201⟩, step5202⟩, True.intro⟩, step5203⟩, step5204⟩, step5205⟩, step5206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5207 : Forces 13 101 7 [1,0,0,5,0,2,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step5208 : Forces 13 101 7 [1,6,0,5,0,2,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5209 : Forces 13 101 7 [1,0,6,5,0,2,0,0,0,0,3,4] [] Required := by
  refine priced 10002 [(15,p 0x65965324e62241481ca31a3082),(122,p 0x6595d324e62239481ca3122082),(638,p 0x6595d324e61e314818a3122082),(106,p 0x6594d320e61e314814a3122082),(304,p 0x6574d120e61e314814a3122082),(107,p 0x32ba6890730f18a4122082),(365,p 0x329a6890730d14a4122082)] ?_
  decide +kernel

theorem step5210 : Forces 13 101 7 [1,0,0,5,6,2,0,0,0,0,3,4] [] Required := by
  refine priced 10001 [(203,p 0x65965324e610728839079a3082),(564,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(158,p 0x65744f1ce60e728739048a1082),(67,p 0x65344f1ce60e728739048a1082),(158,p 0x194d11ce70a1082)] ?_
  decide +kernel

theorem step5211 : Forces 13 101 7 [1,0,0,5,0,2,6,0,0,0,3,4] [] Required := by
  refine priced 10000 [(79,p 0x65964c41c5a0c44829079a3082),(715,p 0x65954941c4a0c3c72905922082),(476,p 0x6574c941c420c3c72904922082),(159,p 0x6574c841c420c3c72904922082),(79,p 0xca6890838841848a1082),(476,p 0x529421080a1082)] ?_
  decide +kernel

theorem step26388 : Forces 13 101 9 [1,0,0,5,0,2,0,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step110031 : Forces 13 101 11 [1,8,0,5,0,2,0,6,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110032 : Forces 13 101 11 [1,8,10,5,0,2,0,6,0,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110033 : Forces 13 101 11 [1,8,0,5,10,2,0,6,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(417,p 0x1725291e39cc),(417,p 0x5c94a439ce),(416,p 0x5494a439ce),(417,p 0x2a4a52)] ?_
  decide +kernel

theorem step176941 : Forces 13 101 12 [1,8,0,5,0,2,10,6,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step176942 : Forces 13 101 12 [1,8,11,5,0,2,10,6,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step176943 : Forces 13 101 12 [1,8,0,5,11,2,10,6,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step176944 : Forces 13 101 12 [1,8,0,5,0,2,10,6,11,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step176945 : Forces 13 101 12 [1,8,0,5,0,2,10,6,0,11,3,4] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step110034 : Forces 13 101 11 [1,8,0,5,0,2,10,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step176941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176942⟩, True.intro⟩, step176943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176944⟩, step176945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110035 : Forces 13 101 11 [1,8,0,5,0,2,0,6,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step176946 : Forces 13 101 12 [1,8,0,5,0,2,0,6,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176947 : Forces 13 101 12 [1,8,11,5,0,2,0,6,0,10,3,4] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step176948 : Forces 13 101 12 [1,8,0,5,11,2,0,6,0,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176949 : Forces 13 101 12 [1,8,0,5,0,2,11,6,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step176950 : Forces 13 101 12 [1,8,0,5,0,2,0,6,11,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step110036 : Forces 13 101 11 [1,8,0,5,0,2,0,6,0,10,3,4] [] Required := by
  refine splitGap ?_ step176946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176947⟩, True.intro⟩, step176948⟩, True.intro⟩, step176949⟩, True.intro⟩, step176950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57739 : Forces 13 101 10 [1,8,0,5,0,2,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step110031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110032⟩, True.intro⟩, step110033⟩, True.intro⟩, step110034⟩, True.intro⟩, step110035⟩, step110036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26389 : Forces 13 101 9 [1,8,0,5,0,2,0,6,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step57739
  decide +kernel

theorem step26390 : Forces 13 101 9 [1,0,8,5,0,2,0,6,0,0,3,4] [] Required := by
  refine priced 10002 [(66,p 0x32c98941930e626414820a31a3082),(33,p 0x32c98941324e62241481ca31a3082),(792,p 0x32c96941324e61e314818a3122082),(710,p 0x194c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step26391 : Forces 13 101 9 [1,0,0,5,8,2,0,6,0,0,3,4] [] Required := by
  refine priced 10001 [(217,p 0x32c98941324e610728839069a3082),(435,p 0x32c98941324e61072883906962882),(218,p 0x32c96941324e61072873905922082),(217,p 0x32c96941120e61072873905922082)] ?_
  decide +kernel

theorem step26392 : Forces 13 101 9 [1,0,0,5,0,2,8,6,0,0,3,4] [] Required := by
  refine priced 10007 [(556,p 0x32c98940c49c624c4c829089a3082),(555,p 0xc92948529448e1882)] ?_
  decide +kernel

theorem step26393 : Forces 13 101 9 [1,0,0,5,0,2,0,6,8,0,3,4] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc4472906922082),(1,p 0x3262922d482649cc4472906922082),(1,p 0x3262922d482649cc3c62906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step57740 : Forces 13 101 10 [1,0,0,5,0,2,0,6,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step264873 : Forces 13 101 13 [1,9,0,5,0,2,0,6,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264874 : Forces 13 101 13 [1,9,12,5,0,2,0,6,0,8,3,4] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step264875 : Forces 13 101 13 [1,9,0,5,12,2,0,6,0,8,3,4] [] Required := by
  refine priced 21 [(1,p 0x64c4a0992730839441c83c618830c2),(1,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step354849 : Forces 13 101 14 [1,9,0,5,0,2,12,6,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354850 : Forces 13 101 14 [1,9,13,5,0,2,12,6,0,8,3,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step354851 : Forces 13 101 14 [1,9,0,5,13,2,12,6,0,8,3,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step354852 : Forces 13 101 14 [1,9,0,5,0,2,12,6,13,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step264876 : Forces 13 101 13 [1,9,0,5,0,2,12,6,0,8,3,4] [] Required := by
  refine splitGap ?_ step354849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354850⟩, True.intro⟩, step354851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264877 : Forces 13 101 13 [1,9,0,5,0,2,0,6,12,8,3,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step176951 : Forces 13 101 12 [1,9,0,5,0,2,0,6,0,8,3,4] [] Required := by
  refine splitGap ?_ step264873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264874⟩, True.intro⟩, step264875⟩, True.intro⟩, step264876⟩, True.intro⟩, step264877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110037 : Forces 13 101 11 [1,9,0,5,0,2,0,6,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step176951
  decide +kernel

theorem step57741 : Forces 13 101 10 [1,9,0,5,0,2,0,6,0,8,3,4] [] Required := by
  refine advance 0 2 ?_ step110037
  decide +kernel

theorem step57742 : Forces 13 101 10 [1,0,9,5,0,2,0,6,0,8,3,4] [] Required := by
  refine priced 9998 [(156,p 0xc98941930e622414820a31a3082),(313,p 0xc98941324e622394818a3122082),(312,p 0xb92941120e61a314814a3122082),(781,p 0x5c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step57743 : Forces 13 101 10 [1,0,0,5,9,2,0,6,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step57744 : Forces 13 101 10 [1,0,0,5,0,2,9,6,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step57745 : Forces 13 101 10 [1,0,0,5,0,2,0,6,9,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step26394 : Forces 13 101 9 [1,0,0,5,0,2,0,6,0,8,3,4] [] Required := by
  refine splitGap ?_ step57740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57741⟩, step57742⟩, True.intro⟩, step57743⟩, True.intro⟩, step57744⟩, True.intro⟩, step57745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11997 : Forces 13 101 8 [1,0,0,5,0,2,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step26388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26389⟩, step26390⟩, True.intro⟩, step26391⟩, True.intro⟩, step26392⟩, True.intro⟩, step26393⟩, step26394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5212 : Forces 13 101 7 [1,0,0,5,0,2,0,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11997
  decide +kernel

theorem step5213 : Forces 13 101 7 [1,0,0,5,0,2,0,0,6,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5214 : Forces 13 101 7 [1,0,0,5,0,2,0,0,0,6,3,4] [] Required := by
  refine priced 9998 [(333,p 0x32ca649cc4472906922082),(667,p 0x32ba241cc3c72906922082),(333,p 0x32aa241cc3c62904922082),(667,p 0x44f1ce60a1082),(333,p 0x21080a1082)] ?_
  decide +kernel

theorem step1954 : Forces 13 101 6 [1,0,0,5,0,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step5207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5208⟩, step5209⟩, True.intro⟩, step5210⟩, True.intro⟩, step5211⟩, step5212⟩, step5213⟩, step5214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1955 : Forces 13 101 6 [1,0,0,0,5,2,0,0,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step1956 : Forces 13 101 6 [1,0,0,0,0,2,5,0,0,0,3,4] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

end Pure13L101
