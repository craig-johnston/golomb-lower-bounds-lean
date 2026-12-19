import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38401 : Forces 13 101 9 [1,0,0,0,6,0,3,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step141177 : Forces 13 101 11 [1,8,0,0,6,0,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218864 : Forces 13 101 12 [1,8,10,0,6,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311969 : Forces 13 101 13 [1,8,10,11,6,0,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311970 : Forces 13 101 13 [1,8,10,11,6,12,3,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step311971 : Forces 13 101 13 [1,8,10,11,6,0,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step311972 : Forces 13 101 13 [1,8,10,11,6,0,3,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step218865 : Forces 13 101 12 [1,8,10,11,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311970⟩, True.intro⟩, step311971⟩, True.intro⟩, step311972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311973 : Forces 13 101 13 [1,8,10,0,6,11,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311974 : Forces 13 101 13 [1,8,10,12,6,11,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step311975 : Forces 13 101 13 [1,8,10,0,6,11,3,12,4,0,5,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step311976 : Forces 13 101 13 [1,8,10,0,6,11,3,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step218866 : Forces 13 101 12 [1,8,10,0,6,11,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311975⟩, True.intro⟩, step311976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218867 : Forces 13 101 12 [1,8,10,0,6,0,3,11,4,0,5,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step218868 : Forces 13 101 12 [1,8,10,0,6,0,3,0,4,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step141178 : Forces 13 101 11 [1,8,10,0,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218865⟩, True.intro⟩, step218866⟩, True.intro⟩, step218867⟩, True.intro⟩, step218868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218869 : Forces 13 101 12 [1,8,0,10,6,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311977 : Forces 13 101 13 [1,8,11,10,6,0,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311978 : Forces 13 101 13 [1,8,11,10,6,12,3,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step311979 : Forces 13 101 13 [1,8,11,10,6,0,3,12,4,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step311980 : Forces 13 101 13 [1,8,11,10,6,0,3,0,4,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step218870 : Forces 13 101 12 [1,8,11,10,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311978⟩, True.intro⟩, step311979⟩, True.intro⟩, step311980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311981 : Forces 13 101 13 [1,8,0,10,6,11,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311982 : Forces 13 101 13 [1,8,12,10,6,11,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step311983 : Forces 13 101 13 [1,8,0,10,6,11,3,12,4,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step311984 : Forces 13 101 13 [1,8,0,10,6,11,3,0,4,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step218871 : Forces 13 101 12 [1,8,0,10,6,11,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311983⟩, True.intro⟩, step311984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218872 : Forces 13 101 12 [1,8,0,10,6,0,3,11,4,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e549314418834518828c2),(416,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step218873 : Forces 13 101 12 [1,8,0,10,6,0,3,0,4,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step141179 : Forces 13 101 11 [1,8,0,10,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218870⟩, True.intro⟩, True.intro⟩, step218871⟩, True.intro⟩, step218872⟩, True.intro⟩, step218873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218874 : Forces 13 101 12 [1,8,0,0,6,10,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step218875 : Forces 13 101 12 [1,8,11,0,6,10,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step311985 : Forces 13 101 13 [1,8,0,11,6,10,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311986 : Forces 13 101 13 [1,8,12,11,6,10,3,0,4,0,5,2] [] Required := by
  refine priced 9999 [(1304,p 0x3262924c941c4a0c),(435,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step311987 : Forces 13 101 13 [1,8,0,11,6,10,3,12,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step311988 : Forces 13 101 13 [1,8,0,11,6,10,3,0,4,12,5,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step218876 : Forces 13 101 12 [1,8,0,11,6,10,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311987⟩, True.intro⟩, step311988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218877 : Forces 13 101 12 [1,8,0,0,6,10,3,11,4,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x64c5246290314714a31134518828c2),(416,p 0x326292314816a3912c518828c2)] ?_
  decide +kernel

theorem step218878 : Forces 13 101 12 [1,8,0,0,6,10,3,0,4,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step141180 : Forces 13 101 11 [1,8,0,0,6,10,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218875⟩, step218876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218877⟩, True.intro⟩, step218878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141181 : Forces 13 101 11 [1,8,0,0,6,0,3,10,4,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c992628f2c518828c2),(455,p 0xe630b1c318818c2)] ?_
  decide +kernel

theorem step141182 : Forces 13 101 11 [1,8,0,0,6,0,3,0,4,10,5,2] [] Required := by
  refine priced 10000 [(441,p 0x64c41c890628f2c518828c2),(1471,p 0x4c841c78e628b24318818c2),(147,p 0x890838f1cc51618c6),(882,p 0x2108)] ?_
  decide +kernel

theorem step80509 : Forces 13 101 10 [1,8,0,0,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141178⟩, step141179⟩, True.intro⟩, step141180⟩, True.intro⟩, step141181⟩, True.intro⟩, step141182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38402 : Forces 13 101 9 [1,8,0,0,6,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step80509
  decide +kernel

theorem step80510 : Forces 13 101 10 [1,0,8,0,6,0,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218879 : Forces 13 101 12 [1,9,8,0,6,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218880 : Forces 13 101 12 [1,9,8,11,6,0,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step218881 : Forces 13 101 12 [1,9,8,0,6,11,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step218882 : Forces 13 101 12 [1,9,8,0,6,0,3,11,4,0,5,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step218883 : Forces 13 101 12 [1,9,8,0,6,0,3,0,4,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step141183 : Forces 13 101 11 [1,9,8,0,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218880⟩, True.intro⟩, step218881⟩, True.intro⟩, step218882⟩, True.intro⟩, step218883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80511 : Forces 13 101 10 [1,9,8,0,6,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141183
  decide +kernel

theorem step80512 : Forces 13 101 10 [1,0,8,9,6,0,3,0,4,0,5,2] [] Required := by
  refine priced 10003 [(167,p 0x19314932620e4c931439881cc3162882),(333,p 0x1931492e520e4c931439881cc3162882),(167,p 0x1931492e520e4c8314398818c3162882),(583,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step141184 : Forces 13 101 11 [1,0,8,0,6,9,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141185 : Forces 13 101 11 [1,10,8,0,6,9,3,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step141186 : Forces 13 101 11 [1,0,8,10,6,9,3,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step141187 : Forces 13 101 11 [1,0,8,0,6,9,3,10,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step141188 : Forces 13 101 11 [1,0,8,0,6,9,3,0,4,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step80513 : Forces 13 101 10 [1,0,8,0,6,9,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141185⟩, True.intro⟩, step141186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141187⟩, True.intro⟩, step141188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80514 : Forces 13 101 10 [1,0,8,0,6,0,3,9,4,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c992628f1883162882),(513,p 0x294a10630910830e1882),(256,p 0x14a50910830e1882)] ?_
  decide +kernel

theorem step80515 : Forces 13 101 10 [1,0,8,0,6,0,3,0,4,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38403 : Forces 13 101 9 [1,0,8,0,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80511⟩, True.intro⟩, step80512⟩, True.intro⟩, step80513⟩, True.intro⟩, step80514⟩, True.intro⟩, step80515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80516 : Forces 13 101 10 [1,0,0,8,6,0,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step218884 : Forces 13 101 12 [1,9,0,8,6,0,3,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218885 : Forces 13 101 12 [1,9,11,8,6,0,3,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c73143988),(1,p 0x1931492a4a0e4c73143988)] ?_
  decide +kernel

theorem step218886 : Forces 13 101 12 [1,9,0,8,6,11,3,0,4,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218887 : Forces 13 101 12 [1,9,0,8,6,0,3,11,4,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step218888 : Forces 13 101 12 [1,9,0,8,6,0,3,0,4,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x32620e4c8314398834518828c2),(3,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step141189 : Forces 13 101 11 [1,9,0,8,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step218884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218885⟩, True.intro⟩, True.intro⟩, step218886⟩, True.intro⟩, step218887⟩, True.intro⟩, step218888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80517 : Forces 13 101 10 [1,9,0,8,6,0,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141189
  decide +kernel

theorem step80518 : Forces 13 101 10 [1,0,9,8,6,0,3,0,4,0,5,2] [] Required := by
  refine priced 10003 [(167,p 0x19314932620e4c931439881cc3162882),(333,p 0x1931492e520e4c931439881cc3162882),(167,p 0x1931492e520e4c8314398818c3162882),(583,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step80519 : Forces 13 101 10 [1,0,0,8,6,9,3,0,4,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e310614828941079e3882),(4,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step80520 : Forces 13 101 10 [1,0,0,8,6,0,3,9,4,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step80521 : Forces 13 101 10 [1,0,0,8,6,0,3,0,4,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step38404 : Forces 13 101 9 [1,0,0,8,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80517⟩, step80518⟩, True.intro⟩, True.intro⟩, step80519⟩, True.intro⟩, step80520⟩, True.intro⟩, step80521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80522 : Forces 13 101 10 [1,0,0,0,6,8,3,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step311989 : Forces 13 101 13 [1,9,0,0,6,8,3,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step383053 : Forces 13 101 14 [1,9,12,0,6,8,3,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383054 : Forces 13 101 14 [1,9,12,13,6,8,3,0,4,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step383055 : Forces 13 101 14 [1,9,12,0,6,8,3,13,4,0,5,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step383056 : Forces 13 101 14 [1,9,12,0,6,8,3,0,4,13,5,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step311990 : Forces 13 101 13 [1,9,12,0,6,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step383053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383055⟩, True.intro⟩, step383056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311991 : Forces 13 101 13 [1,9,0,12,6,8,3,0,4,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(834,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step311992 : Forces 13 101 13 [1,9,0,0,6,8,3,12,4,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x19314914a40f24418820c2),(1,p 0xc94a48b1c318818c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step311993 : Forces 13 101 13 [1,9,0,0,6,8,3,0,4,12,5,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step218889 : Forces 13 101 12 [1,9,0,0,6,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step311989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311990⟩, step311991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311992⟩, True.intro⟩, step311993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141190 : Forces 13 101 11 [1,9,0,0,6,8,3,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step218889
  decide +kernel

theorem step80523 : Forces 13 101 10 [1,9,0,0,6,8,3,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step141190
  decide +kernel

theorem step141191 : Forces 13 101 11 [1,0,9,0,6,8,3,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141192 : Forces 13 101 11 [1,10,9,0,6,8,3,0,4,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141193 : Forces 13 101 11 [1,0,9,10,6,8,3,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141194 : Forces 13 101 11 [1,0,9,0,6,8,3,10,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step141195 : Forces 13 101 11 [1,0,9,0,6,8,3,0,4,10,5,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step80524 : Forces 13 101 10 [1,0,9,0,6,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step141191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141192⟩, True.intro⟩, step141193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141194⟩, True.intro⟩, step141195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80525 : Forces 13 101 10 [1,0,0,9,6,8,3,0,4,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e310614828941079e3882),(4,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step80526 : Forces 13 101 10 [1,0,0,0,6,8,3,9,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step80527 : Forces 13 101 10 [1,0,0,0,6,8,3,0,4,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step38405 : Forces 13 101 9 [1,0,0,0,6,8,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step80522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80523⟩, step80524⟩, step80525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80526⟩, True.intro⟩, step80527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38406 : Forces 13 101 9 [1,0,0,0,6,0,3,8,4,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step38407 : Forces 13 101 9 [1,0,0,0,6,0,3,0,4,8,5,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17259 : Forces 13 101 8 [1,0,0,0,6,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step38401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38402⟩, step38403⟩, step38404⟩, True.intro⟩, step38405⟩, True.intro⟩, step38406⟩, True.intro⟩, step38407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8027 : Forces 13 101 7 [1,0,0,0,6,0,3,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17259
  decide +kernel

theorem step38408 : Forces 13 101 9 [1,0,0,0,0,6,3,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step38409 : Forces 13 101 9 [1,8,0,0,0,6,3,0,4,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step38410 : Forces 13 101 9 [1,0,8,0,0,6,3,0,4,0,5,2] [] Required := by
  refine priced 10002 [(1000,p 0x3262924c941c4a0c3cf1483122082),(667,p 0x3262924c941c4a0c3cb10830e1882),(333,p 0x14a50a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step38411 : Forces 13 101 9 [1,0,0,8,0,6,3,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step38412 : Forces 13 101 9 [1,0,0,0,8,6,3,0,4,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x32629264c41c620c2d052679e3882),(3,p 0x32629254941c4a0c21051e6922082),(7,p 0x193149264a0e21061e48e1882),(11,p 0x38a1082)] ?_
  decide +kernel

theorem step38413 : Forces 13 101 9 [1,0,0,0,0,6,3,8,4,0,5,2] [] Required := by
  refine priced 10000 [(161,p 0x326292314818a38c518aa689a3082),(1022,p 0x64c52479a4922082),(430,p 0xc52869638e1882),(269,p 0x69238a1082)] ?_
  decide +kernel

theorem step38414 : Forces 13 101 9 [1,0,0,0,0,6,3,0,4,8,5,2] [] Required := by
  refine priced 10000 [(183,p 0xc94838941889e5922082),(1056,p 0x992838841879a4922082),(183,p 0x992838841879a48e1882),(275,p 0x4c841c79a38e1882),(46,p 0x4c841c69638e1882),(275,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step17260 : Forces 13 101 8 [1,0,0,0,0,6,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step38408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38409⟩, step38410⟩, step38411⟩, step38412⟩, True.intro⟩, True.intro⟩, step38413⟩, True.intro⟩, step38414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8028 : Forces 13 101 7 [1,0,0,0,0,6,3,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17260
  decide +kernel

theorem step8029 : Forces 13 101 7 [1,0,0,0,0,0,3,6,4,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482689a5962882),(555,p 0x32629231482689a5922082),(1111,p 0x1a59238a1082)] ?_
  decide +kernel

theorem step8030 : Forces 13 101 7 [1,0,0,0,0,0,3,0,4,6,5,2] [] Required := by
  refine priced 10002 [(455,p 0x192d072279e5922082),(454,p 0x1325071e79658e1882),(909,p 0x1321071e69648e1882),(909,p 0x21081e59638a1082)] ?_
  decide +kernel

theorem step3107 : Forces 13 101 6 [1,0,0,0,0,0,3,0,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d465925072689e5962882),(1,p 0x3262d465325072279a4922082),(1,p 0x3262d44d321071e69638e1882)] ?_
  decide +kernel

theorem step17261 : Forces 13 101 8 [1,5,0,0,0,0,3,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step38415 : Forces 13 101 9 [1,5,7,0,0,0,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step38416 : Forces 13 101 9 [1,5,7,8,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step80528 : Forces 13 101 10 [1,5,7,0,8,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80529 : Forces 13 101 10 [1,5,7,9,8,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step80530 : Forces 13 101 10 [1,5,7,0,8,9,3,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80531 : Forces 13 101 10 [1,5,7,0,8,0,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step80532 : Forces 13 101 10 [1,5,7,0,8,0,3,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step80533 : Forces 13 101 10 [1,5,7,0,8,0,3,0,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step38417 : Forces 13 101 9 [1,5,7,0,8,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80529⟩, True.intro⟩, step80530⟩, True.intro⟩, step80531⟩, step80532⟩, True.intro⟩, step80533⟩, True.intro⟩
  decide +kernel

theorem step80534 : Forces 13 101 10 [1,5,7,0,0,8,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step80535 : Forces 13 101 10 [1,5,7,9,0,8,3,0,0,4,0,2] [] Required := by
  refine priced 10005 [(118,p 0x3262d46592d0714831320a40e51872883942),(353,p 0x64c5a8aa64a0e21061e2948),(823,p 0x64c5a8aa6420e21061e2948),(1059,p 0x19316a2a8908388418394a)] ?_
  decide +kernel

theorem step80536 : Forces 13 101 10 [1,5,7,0,9,8,3,0,0,4,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step80537 : Forces 13 101 10 [1,5,7,0,0,8,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step80538 : Forces 13 101 10 [1,5,7,0,0,8,3,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step80539 : Forces 13 101 10 [1,5,7,0,0,8,3,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38418 : Forces 13 101 9 [1,5,7,0,0,8,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80535⟩, step80536⟩, True.intro⟩, True.intro⟩, step80537⟩, step80538⟩, True.intro⟩, step80539⟩, True.intro⟩
  decide +kernel

theorem step80540 : Forces 13 101 10 [1,5,7,0,0,0,3,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step80541 : Forces 13 101 10 [1,5,7,9,0,0,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step141196 : Forces 13 101 11 [1,5,7,0,9,0,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141197 : Forces 13 101 11 [1,5,7,10,9,0,3,8,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4c83143988),(833,p 0x19316a2a4a50252722318a),(833,p 0x3262d44c94a0398c)] ?_
  decide +kernel

theorem step141198 : Forces 13 101 11 [1,5,7,0,9,10,3,8,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step141199 : Forces 13 101 11 [1,5,7,0,9,0,3,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step141200 : Forces 13 101 11 [1,5,7,0,9,0,3,8,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80542 : Forces 13 101 10 [1,5,7,0,9,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141197⟩, True.intro⟩, step141198⟩, True.intro⟩, True.intro⟩, step141199⟩, True.intro⟩, step141200⟩, True.intro⟩
  decide +kernel

theorem step80543 : Forces 13 101 10 [1,5,7,0,0,9,3,8,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80544 : Forces 13 101 10 [1,5,7,0,0,0,3,8,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step80545 : Forces 13 101 10 [1,5,7,0,0,0,3,8,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38419 : Forces 13 101 9 [1,5,7,0,0,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step80540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80541⟩, step80542⟩, step80543⟩, True.intro⟩, True.intro⟩, step80544⟩, True.intro⟩, step80545⟩, True.intro⟩
  decide +kernel

theorem step38420 : Forces 13 101 9 [1,5,7,0,0,0,3,0,8,4,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step38421 : Forces 13 101 9 [1,5,7,0,0,0,3,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step17262 : Forces 13 101 8 [1,5,7,0,0,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38416⟩, step38417⟩, step38418⟩, True.intro⟩, step38419⟩, step38420⟩, True.intro⟩, step38421⟩, True.intro⟩
  decide +kernel

theorem step38422 : Forces 13 101 9 [1,5,0,7,0,0,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38423 : Forces 13 101 9 [1,5,8,7,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step80546 : Forces 13 101 10 [1,5,0,7,8,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step80547 : Forces 13 101 10 [1,5,9,7,8,0,3,0,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step80548 : Forces 13 101 10 [1,5,0,7,8,9,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(1250,p 0x19316a32a928388418420a2c418820c2),(208,p 0x64c5a8aa2420e24318818c2),(417,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step141201 : Forces 13 101 11 [1,5,0,7,8,0,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141202 : Forces 13 101 11 [1,5,10,7,8,0,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141203 : Forces 13 101 11 [1,5,0,7,8,10,3,9,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141204 : Forces 13 101 11 [1,5,0,7,8,0,3,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141205 : Forces 13 101 11 [1,5,0,7,8,0,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80549 : Forces 13 101 10 [1,5,0,7,8,0,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141202⟩, True.intro⟩, True.intro⟩, step141203⟩, True.intro⟩, True.intro⟩, step141204⟩, True.intro⟩, step141205⟩, True.intro⟩
  decide +kernel

theorem step80550 : Forces 13 101 10 [1,5,0,7,8,0,3,0,9,4,0,2] [] Required := by
  refine priced 10003 [(476,p 0x3262d431692a520e44731439882c518828c2),(953,p 0x3262d431692a520e447314398824418820c2)] ?_
  decide +kernel

theorem step80551 : Forces 13 101 10 [1,5,0,7,8,0,3,0,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step38424 : Forces 13 101 9 [1,5,0,7,8,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80547⟩, True.intro⟩, True.intro⟩, step80548⟩, True.intro⟩, step80549⟩, step80550⟩, True.intro⟩, step80551⟩, True.intro⟩
  decide +kernel

theorem step80552 : Forces 13 101 10 [1,5,0,7,0,8,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step80553 : Forces 13 101 10 [1,5,9,7,0,8,3,0,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step80554 : Forces 13 101 10 [1,5,0,7,9,8,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(1250,p 0x19316a32a928388418420a2c418820c2),(208,p 0x64c5a8aa2420e24318818c2),(417,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step141206 : Forces 13 101 11 [1,5,0,7,0,8,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141207 : Forces 13 101 11 [1,5,10,7,0,8,3,9,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step141208 : Forces 13 101 11 [1,5,0,7,10,8,3,9,0,4,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step141209 : Forces 13 101 11 [1,5,0,7,0,8,3,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step141210 : Forces 13 101 11 [1,5,0,7,0,8,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80555 : Forces 13 101 10 [1,5,0,7,0,8,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141207⟩, True.intro⟩, step141208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141209⟩, True.intro⟩, step141210⟩, True.intro⟩
  decide +kernel

theorem step80556 : Forces 13 101 10 [1,5,0,7,0,8,3,0,9,4,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step80557 : Forces 13 101 10 [1,5,0,7,0,8,3,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38425 : Forces 13 101 9 [1,5,0,7,0,8,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80553⟩, True.intro⟩, step80554⟩, True.intro⟩, True.intro⟩, step80555⟩, step80556⟩, True.intro⟩, step80557⟩, True.intro⟩
  decide +kernel

theorem step80558 : Forces 13 101 10 [1,5,0,7,0,0,3,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step80559 : Forces 13 101 10 [1,5,9,7,0,0,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step141211 : Forces 13 101 11 [1,5,0,7,9,0,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141212 : Forces 13 101 11 [1,5,10,7,9,0,3,8,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141213 : Forces 13 101 11 [1,5,0,7,9,10,3,8,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141214 : Forces 13 101 11 [1,5,0,7,9,0,3,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141215 : Forces 13 101 11 [1,5,0,7,9,0,3,8,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step80560 : Forces 13 101 10 [1,5,0,7,9,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141212⟩, True.intro⟩, True.intro⟩, step141213⟩, True.intro⟩, True.intro⟩, step141214⟩, True.intro⟩, step141215⟩, True.intro⟩
  decide +kernel

theorem step141216 : Forces 13 101 11 [1,5,0,7,0,9,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141217 : Forces 13 101 11 [1,5,10,7,0,9,3,8,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step141218 : Forces 13 101 11 [1,5,0,7,10,9,3,8,0,4,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step141219 : Forces 13 101 11 [1,5,0,7,0,9,3,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step141220 : Forces 13 101 11 [1,5,0,7,0,9,3,8,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step80561 : Forces 13 101 10 [1,5,0,7,0,9,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141217⟩, True.intro⟩, step141218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141219⟩, True.intro⟩, step141220⟩, True.intro⟩
  decide +kernel

theorem step80562 : Forces 13 101 10 [1,5,0,7,0,0,3,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step80563 : Forces 13 101 10 [1,5,0,7,0,0,3,8,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38426 : Forces 13 101 9 [1,5,0,7,0,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step80558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80559⟩, True.intro⟩, step80560⟩, step80561⟩, True.intro⟩, True.intro⟩, step80562⟩, True.intro⟩, step80563⟩, True.intro⟩
  decide +kernel

theorem step38427 : Forces 13 101 9 [1,5,0,7,0,0,3,0,8,4,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step80564 : Forces 13 101 10 [1,5,0,7,0,0,3,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step80565 : Forces 13 101 10 [1,5,9,7,0,0,3,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step218890 : Forces 13 101 12 [1,5,0,7,9,0,3,0,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218891 : Forces 13 101 12 [1,5,11,7,9,0,3,0,0,4,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step218892 : Forces 13 101 12 [1,5,0,7,9,11,3,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step218893 : Forces 13 101 12 [1,5,0,7,9,0,3,11,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step383057 : Forces 13 101 14 [1,5,0,7,9,0,3,0,11,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383058 : Forces 13 101 14 [1,5,13,7,9,0,3,0,11,4,8,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step383059 : Forces 13 101 14 [1,5,0,7,9,13,3,0,11,4,8,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step383060 : Forces 13 101 14 [1,5,0,7,9,0,3,13,11,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step311994 : Forces 13 101 13 [1,5,0,7,9,0,3,0,11,4,8,2] [] Required := by
  refine splitGap ?_ step383057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383058⟩, True.intro⟩, True.intro⟩, step383059⟩, True.intro⟩, step383060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218894 : Forces 13 101 12 [1,5,0,7,9,0,3,0,11,4,8,2] [] Required := by
  refine advance 9 11 ?_ step311994
  decide +kernel

theorem step141221 : Forces 13 101 11 [1,5,0,7,9,0,3,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step218890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218891⟩, True.intro⟩, True.intro⟩, step218892⟩, True.intro⟩, step218893⟩, step218894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80566 : Forces 13 101 10 [1,5,0,7,9,0,3,0,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step141221
  decide +kernel

theorem step80567 : Forces 13 101 10 [1,5,0,7,0,9,3,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step80568 : Forces 13 101 10 [1,5,0,7,0,0,3,9,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80569 : Forces 13 101 10 [1,5,0,7,0,0,3,0,9,4,8,2] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step38428 : Forces 13 101 9 [1,5,0,7,0,0,3,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step80564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80565⟩, True.intro⟩, step80566⟩, step80567⟩, True.intro⟩, step80568⟩, step80569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17263 : Forces 13 101 8 [1,5,0,7,0,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38423⟩, True.intro⟩, step38424⟩, step38425⟩, True.intro⟩, step38426⟩, step38427⟩, True.intro⟩, step38428⟩, True.intro⟩
  decide +kernel

end Pure13L101
