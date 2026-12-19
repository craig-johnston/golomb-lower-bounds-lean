import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31737 : Forces 13 101 9 [1,3,0,5,7,0,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31738 : Forces 13 101 9 [1,3,8,5,7,0,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step31739 : Forces 13 101 9 [1,3,0,5,7,8,6,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step67239 : Forces 13 101 10 [1,3,0,5,7,0,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67240 : Forces 13 101 10 [1,3,9,5,7,0,6,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67241 : Forces 13 101 10 [1,3,0,5,7,9,6,8,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step67242 : Forces 13 101 10 [1,3,0,5,7,0,6,8,9,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step67243 : Forces 13 101 10 [1,3,0,5,7,0,6,8,0,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step123006 : Forces 13 101 11 [1,3,0,5,7,0,6,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123007 : Forces 13 101 11 [1,3,10,5,7,0,6,8,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123008 : Forces 13 101 11 [1,3,0,5,7,10,6,8,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step123009 : Forces 13 101 11 [1,3,0,5,7,0,6,8,10,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c5205a8e4c831441882c518828c2),(278,p 0xc98a48b520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step366837 : Forces 13 101 14 [1,3,0,5,7,0,6,8,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366838 : Forces 13 101 14 [1,3,13,5,7,0,6,8,0,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366839 : Forces 13 101 14 [1,3,0,5,7,13,6,8,0,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step366840 : Forces 13 101 14 [1,3,0,5,7,0,6,8,13,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step285938 : Forces 13 101 13 [1,3,0,5,7,0,6,8,0,10,9,2] [] Required := by
  refine splitGap ?_ step366837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366838⟩, True.intro⟩, True.intro⟩, step366839⟩, True.intro⟩, True.intro⟩, step366840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196605 : Forces 13 101 12 [1,3,0,5,7,0,6,8,0,10,9,2] [] Required := by
  refine advance 3 5 ?_ step285938
  decide +kernel

theorem step123010 : Forces 13 101 11 [1,3,0,5,7,0,6,8,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196605
  decide +kernel

theorem step67244 : Forces 13 101 10 [1,3,0,5,7,0,6,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step123006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123007⟩, True.intro⟩, True.intro⟩, step123008⟩, True.intro⟩, True.intro⟩, step123009⟩, step123010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31740 : Forces 13 101 9 [1,3,0,5,7,0,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step67239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67240⟩, True.intro⟩, True.intro⟩, step67241⟩, True.intro⟩, True.intro⟩, step67242⟩, step67243⟩, step67244⟩, True.intro⟩
  decide +kernel

theorem step67245 : Forces 13 101 10 [1,3,0,5,7,0,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67246 : Forces 13 101 10 [1,3,9,5,7,0,6,0,8,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67247 : Forces 13 101 10 [1,3,0,5,7,9,6,0,8,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step67248 : Forces 13 101 10 [1,3,0,5,7,0,6,9,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step123011 : Forces 13 101 11 [1,3,0,5,7,0,6,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123012 : Forces 13 101 11 [1,3,10,5,7,0,6,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step123013 : Forces 13 101 11 [1,3,0,5,7,10,6,0,8,9,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step123014 : Forces 13 101 11 [1,3,0,5,7,0,6,10,8,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123015 : Forces 13 101 11 [1,3,0,5,7,0,6,0,8,9,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67249 : Forces 13 101 10 [1,3,0,5,7,0,6,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step123011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123012⟩, True.intro⟩, True.intro⟩, step123013⟩, True.intro⟩, step123014⟩, True.intro⟩, True.intro⟩, step123015⟩, True.intro⟩
  decide +kernel

theorem step123016 : Forces 13 101 11 [1,3,0,5,7,0,6,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123017 : Forces 13 101 11 [1,3,10,5,7,0,6,0,8,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step123018 : Forces 13 101 11 [1,3,0,5,7,10,6,0,8,0,9,2] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step123019 : Forces 13 101 11 [1,3,0,5,7,0,6,10,8,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c5205a8e4c831441882c518828c2),(278,p 0xc98a48b520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step366841 : Forces 13 101 14 [1,3,0,5,7,0,6,0,8,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366842 : Forces 13 101 14 [1,3,13,5,7,0,6,0,8,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366843 : Forces 13 101 14 [1,3,0,5,7,13,6,0,8,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step366844 : Forces 13 101 14 [1,3,0,5,7,0,6,13,8,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step285939 : Forces 13 101 13 [1,3,0,5,7,0,6,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step366841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366842⟩, True.intro⟩, True.intro⟩, step366843⟩, True.intro⟩, step366844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196606 : Forces 13 101 12 [1,3,0,5,7,0,6,0,8,10,9,2] [] Required := by
  refine advance 3 5 ?_ step285939
  decide +kernel

theorem step123020 : Forces 13 101 11 [1,3,0,5,7,0,6,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196606
  decide +kernel

theorem step67250 : Forces 13 101 10 [1,3,0,5,7,0,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step123016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123017⟩, True.intro⟩, True.intro⟩, step123018⟩, True.intro⟩, step123019⟩, True.intro⟩, step123020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31741 : Forces 13 101 9 [1,3,0,5,7,0,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67246⟩, True.intro⟩, True.intro⟩, step67247⟩, True.intro⟩, step67248⟩, True.intro⟩, step67249⟩, step67250⟩, True.intro⟩
  decide +kernel

theorem step67251 : Forces 13 101 10 [1,3,0,5,7,0,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67252 : Forces 13 101 10 [1,3,9,5,7,0,6,0,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step123021 : Forces 13 101 11 [1,3,0,5,7,9,6,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123022 : Forces 13 101 11 [1,3,10,5,7,9,6,0,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123023 : Forces 13 101 11 [1,3,0,5,7,9,6,10,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step123024 : Forces 13 101 11 [1,3,0,5,7,9,6,0,10,8,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a18b499310714830a4144a083c718838c2),(833,p 0x64c5a862d254941c420c2c418820c2)] ?_
  decide +kernel

theorem step123025 : Forces 13 101 11 [1,3,0,5,7,9,6,0,0,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67253 : Forces 13 101 10 [1,3,0,5,7,9,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step123021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123023⟩, step123024⟩, True.intro⟩, step123025⟩, True.intro⟩
  decide +kernel

theorem step67254 : Forces 13 101 10 [1,3,0,5,7,0,6,9,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step123026 : Forces 13 101 11 [1,3,0,5,7,0,6,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123027 : Forces 13 101 11 [1,3,10,5,7,0,6,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step123028 : Forces 13 101 11 [1,3,0,5,7,10,6,0,9,8,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step123029 : Forces 13 101 11 [1,3,0,5,7,0,6,10,9,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123030 : Forces 13 101 11 [1,3,0,5,7,0,6,0,9,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67255 : Forces 13 101 10 [1,3,0,5,7,0,6,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step123026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123027⟩, True.intro⟩, True.intro⟩, step123028⟩, True.intro⟩, step123029⟩, True.intro⟩, True.intro⟩, step123030⟩, True.intro⟩
  decide +kernel

theorem step123031 : Forces 13 101 11 [1,3,0,5,7,0,6,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123032 : Forces 13 101 11 [1,3,10,5,7,0,6,0,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123033 : Forces 13 101 11 [1,3,0,5,7,10,6,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step366845 : Forces 13 101 14 [1,3,0,5,7,0,6,10,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366846 : Forces 13 101 14 [1,3,13,5,7,0,6,10,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366847 : Forces 13 101 14 [1,3,0,5,7,13,6,10,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step413050 : Forces 13 101 15 [1,3,0,5,7,0,6,10,13,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413051 : Forces 13 101 15 [1,3,14,5,7,0,6,10,13,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413052 : Forces 13 101 15 [1,3,0,5,7,14,6,10,13,8,9,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step366848 : Forces 13 101 14 [1,3,0,5,7,0,6,10,13,8,9,2] [] Required := by
  refine splitGap ?_ step413050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413051⟩, True.intro⟩, True.intro⟩, step413052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285940 : Forces 13 101 13 [1,3,0,5,7,0,6,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step366845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366846⟩, True.intro⟩, True.intro⟩, step366847⟩, True.intro⟩, True.intro⟩, step366848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196607 : Forces 13 101 12 [1,3,0,5,7,0,6,10,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step285940
  decide +kernel

theorem step123034 : Forces 13 101 11 [1,3,0,5,7,0,6,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196607
  decide +kernel

theorem step366849 : Forces 13 101 14 [1,3,0,5,7,0,6,0,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366850 : Forces 13 101 14 [1,3,13,5,7,0,6,0,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366851 : Forces 13 101 14 [1,3,0,5,7,13,6,0,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step366852 : Forces 13 101 14 [1,3,0,5,7,0,6,13,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step285941 : Forces 13 101 13 [1,3,0,5,7,0,6,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step366849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366850⟩, True.intro⟩, True.intro⟩, step366851⟩, True.intro⟩, step366852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196608 : Forces 13 101 12 [1,3,0,5,7,0,6,0,10,8,9,2] [] Required := by
  refine advance 3 5 ?_ step285941
  decide +kernel

theorem step123035 : Forces 13 101 11 [1,3,0,5,7,0,6,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196608
  decide +kernel

theorem step67256 : Forces 13 101 10 [1,3,0,5,7,0,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step123031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123032⟩, True.intro⟩, True.intro⟩, step123033⟩, True.intro⟩, step123034⟩, step123035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31742 : Forces 13 101 9 [1,3,0,5,7,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67252⟩, True.intro⟩, True.intro⟩, step67253⟩, True.intro⟩, step67254⟩, step67255⟩, True.intro⟩, step67256⟩, True.intro⟩
  decide +kernel

theorem step67257 : Forces 13 101 10 [1,3,0,5,7,0,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67258 : Forces 13 101 10 [1,3,9,5,7,0,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step196609 : Forces 13 101 12 [1,3,0,5,7,9,6,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196610 : Forces 13 101 12 [1,3,11,5,7,9,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step196611 : Forces 13 101 12 [1,3,0,5,7,9,6,11,0,0,8,2] [] Required := by
  refine priced 40 [(2,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940949c4a4c34518828c2),(7,p 0x5294)] ?_
  decide +kernel

theorem step366853 : Forces 13 101 14 [1,3,0,5,7,9,6,0,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step366854 : Forces 13 101 14 [1,3,13,5,7,9,6,0,11,0,8,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step366855 : Forces 13 101 14 [1,3,0,5,7,9,6,13,11,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c524529034518828c2)] ?_
  decide +kernel

theorem step366856 : Forces 13 101 14 [1,3,0,5,7,9,6,0,11,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step285942 : Forces 13 101 13 [1,3,0,5,7,9,6,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step366853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366855⟩, True.intro⟩, step366856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196612 : Forces 13 101 12 [1,3,0,5,7,9,6,0,11,0,8,2] [] Required := by
  refine advance 3 5 ?_ step285942
  decide +kernel

theorem step196613 : Forces 13 101 12 [1,3,0,5,7,9,6,0,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step123036 : Forces 13 101 11 [1,3,0,5,7,9,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step196609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196611⟩, step196612⟩, step196613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67259 : Forces 13 101 10 [1,3,0,5,7,9,6,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123036
  decide +kernel

theorem step196614 : Forces 13 101 12 [1,3,0,5,7,0,6,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196615 : Forces 13 101 12 [1,3,11,5,7,0,6,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step196616 : Forces 13 101 12 [1,3,0,5,7,11,6,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940949c4a4c2c518828c2),(1,p 0x2a4a52),(1,p 0x5294)] ?_
  decide +kernel

theorem step366857 : Forces 13 101 14 [1,3,0,5,7,0,6,9,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366858 : Forces 13 101 14 [1,3,13,5,7,0,6,9,11,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366859 : Forces 13 101 14 [1,3,0,5,7,13,6,9,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step413053 : Forces 13 101 15 [1,3,0,5,7,0,6,9,11,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413054 : Forces 13 101 15 [1,3,14,5,7,0,6,9,11,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step413055 : Forces 13 101 15 [1,3,0,5,7,14,6,9,11,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step366860 : Forces 13 101 14 [1,3,0,5,7,0,6,9,11,13,8,2] [] Required := by
  refine splitGap ?_ step413053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413054⟩, True.intro⟩, True.intro⟩, step413055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285943 : Forces 13 101 13 [1,3,0,5,7,0,6,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step366857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366858⟩, True.intro⟩, True.intro⟩, step366859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196617 : Forces 13 101 12 [1,3,0,5,7,0,6,9,11,0,8,2] [] Required := by
  refine advance 3 5 ?_ step285943
  decide +kernel

theorem step366861 : Forces 13 101 14 [1,3,0,5,7,0,6,9,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366862 : Forces 13 101 14 [1,3,13,5,7,0,6,9,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366863 : Forces 13 101 14 [1,3,0,5,7,13,6,9,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step413056 : Forces 13 101 15 [1,3,0,5,7,0,6,9,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413057 : Forces 13 101 15 [1,3,14,5,7,0,6,9,13,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413058 : Forces 13 101 15 [1,3,0,5,7,14,6,9,13,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step366864 : Forces 13 101 14 [1,3,0,5,7,0,6,9,13,11,8,2] [] Required := by
  refine splitGap ?_ step413056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413057⟩, True.intro⟩, True.intro⟩, step413058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285944 : Forces 13 101 13 [1,3,0,5,7,0,6,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step366861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366862⟩, True.intro⟩, True.intro⟩, step366863⟩, True.intro⟩, True.intro⟩, step366864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196618 : Forces 13 101 12 [1,3,0,5,7,0,6,9,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step285944
  decide +kernel

theorem step123037 : Forces 13 101 11 [1,3,0,5,7,0,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step196614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196615⟩, True.intro⟩, True.intro⟩, step196616⟩, True.intro⟩, True.intro⟩, step196617⟩, step196618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67260 : Forces 13 101 10 [1,3,0,5,7,0,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123037
  decide +kernel

theorem step196619 : Forces 13 101 12 [1,3,0,5,7,0,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196620 : Forces 13 101 12 [1,3,11,5,7,0,6,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366865 : Forces 13 101 14 [1,3,0,5,7,11,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step366866 : Forces 13 101 14 [1,3,13,5,7,11,6,0,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step413059 : Forces 13 101 15 [1,3,0,5,7,11,6,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413060 : Forces 13 101 15 [1,3,14,5,7,11,6,13,9,0,8,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step413061 : Forces 13 101 15 [1,3,0,5,7,11,6,13,9,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step366867 : Forces 13 101 14 [1,3,0,5,7,11,6,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step413059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366868 : Forces 13 101 14 [1,3,0,5,7,11,6,0,9,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step285945 : Forces 13 101 13 [1,3,0,5,7,11,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step366865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366867⟩, True.intro⟩, step366868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196621 : Forces 13 101 12 [1,3,0,5,7,11,6,0,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step285945
  decide +kernel

theorem step366869 : Forces 13 101 14 [1,3,0,5,7,0,6,11,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366870 : Forces 13 101 14 [1,3,13,5,7,0,6,11,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step366871 : Forces 13 101 14 [1,3,0,5,7,13,6,11,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step413062 : Forces 13 101 15 [1,3,0,5,7,0,6,11,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413063 : Forces 13 101 15 [1,3,14,5,7,0,6,11,9,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step413064 : Forces 13 101 15 [1,3,0,5,7,14,6,11,9,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step366872 : Forces 13 101 14 [1,3,0,5,7,0,6,11,9,13,8,2] [] Required := by
  refine splitGap ?_ step413062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413063⟩, True.intro⟩, True.intro⟩, step413064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285946 : Forces 13 101 13 [1,3,0,5,7,0,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step366869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366870⟩, True.intro⟩, True.intro⟩, step366871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196622 : Forces 13 101 12 [1,3,0,5,7,0,6,11,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step285946
  decide +kernel

theorem step366873 : Forces 13 101 14 [1,3,0,5,7,0,6,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366874 : Forces 13 101 14 [1,3,13,5,7,0,6,0,9,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366875 : Forces 13 101 14 [1,3,0,5,7,13,6,0,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step366876 : Forces 13 101 14 [1,3,0,5,7,0,6,13,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step285947 : Forces 13 101 13 [1,3,0,5,7,0,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step366873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366874⟩, True.intro⟩, True.intro⟩, step366875⟩, True.intro⟩, step366876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196623 : Forces 13 101 12 [1,3,0,5,7,0,6,0,9,11,8,2] [] Required := by
  refine advance 3 5 ?_ step285947
  decide +kernel

theorem step123038 : Forces 13 101 11 [1,3,0,5,7,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step196619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196620⟩, True.intro⟩, True.intro⟩, step196621⟩, True.intro⟩, step196622⟩, True.intro⟩, step196623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67261 : Forces 13 101 10 [1,3,0,5,7,0,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123038
  decide +kernel

theorem step196624 : Forces 13 101 12 [1,3,0,5,7,0,6,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196625 : Forces 13 101 12 [1,3,11,5,7,0,6,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196626 : Forces 13 101 12 [1,3,0,5,7,11,6,0,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196627 : Forces 13 101 12 [1,3,0,5,7,0,6,11,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step366877 : Forces 13 101 14 [1,3,0,5,7,0,6,0,11,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366878 : Forces 13 101 14 [1,3,13,5,7,0,6,0,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366879 : Forces 13 101 14 [1,3,0,5,7,13,6,0,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step366880 : Forces 13 101 14 [1,3,0,5,7,0,6,13,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step285948 : Forces 13 101 13 [1,3,0,5,7,0,6,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step366877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366878⟩, True.intro⟩, True.intro⟩, step366879⟩, True.intro⟩, step366880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196628 : Forces 13 101 12 [1,3,0,5,7,0,6,0,11,9,8,2] [] Required := by
  refine advance 3 5 ?_ step285948
  decide +kernel

theorem step123039 : Forces 13 101 11 [1,3,0,5,7,0,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step196624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196625⟩, True.intro⟩, True.intro⟩, step196626⟩, True.intro⟩, step196627⟩, step196628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67262 : Forces 13 101 10 [1,3,0,5,7,0,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123039
  decide +kernel

theorem step31743 : Forces 13 101 9 [1,3,0,5,7,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67258⟩, True.intro⟩, True.intro⟩, step67259⟩, True.intro⟩, step67260⟩, step67261⟩, step67262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14349 : Forces 13 101 8 [1,3,0,5,7,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31738⟩, True.intro⟩, True.intro⟩, step31739⟩, True.intro⟩, step31740⟩, step31741⟩, step31742⟩, step31743⟩, True.intro⟩
  decide +kernel

end Pure13L101
