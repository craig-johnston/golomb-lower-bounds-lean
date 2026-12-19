import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46960 : Forces 13 101 9 [3,1,0,7,0,0,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46961 : Forces 13 101 9 [3,1,8,7,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step46962 : Forces 13 101 9 [3,1,0,7,8,0,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46963 : Forces 13 101 9 [3,1,0,7,0,8,6,0,5,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46964 : Forces 13 101 9 [3,1,0,7,0,0,6,8,5,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46965 : Forces 13 101 9 [3,1,0,7,0,0,6,0,5,8,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step96307 : Forces 13 101 10 [3,1,0,7,0,0,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step96308 : Forces 13 101 10 [3,1,9,7,0,0,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246091 : Forces 13 101 12 [3,1,0,7,9,0,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246092 : Forces 13 101 12 [3,1,11,7,9,0,6,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step342143 : Forces 13 101 13 [3,1,0,7,9,11,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342144 : Forces 13 101 13 [3,1,12,7,9,11,6,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step342145 : Forces 13 101 13 [3,1,0,7,9,11,6,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342146 : Forces 13 101 13 [3,1,0,7,9,11,6,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step246093 : Forces 13 101 12 [3,1,0,7,9,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342145⟩, True.intro⟩, step342146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246094 : Forces 13 101 12 [3,1,0,7,9,0,6,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246095 : Forces 13 101 12 [3,1,0,7,9,0,6,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161162 : Forces 13 101 11 [3,1,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246092⟩, True.intro⟩, True.intro⟩, step246093⟩, True.intro⟩, step246094⟩, True.intro⟩, step246095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96309 : Forces 13 101 10 [3,1,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161162
  decide +kernel

theorem step246096 : Forces 13 101 12 [3,1,0,7,0,9,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246097 : Forces 13 101 12 [3,1,11,7,0,9,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step342147 : Forces 13 101 13 [3,1,0,7,11,9,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342148 : Forces 13 101 13 [3,1,12,7,11,9,6,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step342149 : Forces 13 101 13 [3,1,0,7,11,9,6,12,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342150 : Forces 13 101 13 [3,1,0,7,11,9,6,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step246098 : Forces 13 101 12 [3,1,0,7,11,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342149⟩, True.intro⟩, step342150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342151 : Forces 13 101 13 [3,1,0,7,0,9,6,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342152 : Forces 13 101 13 [3,1,12,7,0,9,6,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342153 : Forces 13 101 13 [3,1,0,7,12,9,6,11,5,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step342154 : Forces 13 101 13 [3,1,0,7,0,9,6,11,5,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step246099 : Forces 13 101 12 [3,1,0,7,0,9,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step342151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342152⟩, True.intro⟩, step342153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246100 : Forces 13 101 12 [3,1,0,7,0,9,6,0,5,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step161163 : Forces 13 101 11 [3,1,0,7,0,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246097⟩, True.intro⟩, step246098⟩, True.intro⟩, True.intro⟩, step246099⟩, True.intro⟩, step246100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96310 : Forces 13 101 10 [3,1,0,7,0,9,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161163
  decide +kernel

theorem step246101 : Forces 13 101 12 [3,1,0,7,0,0,6,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246102 : Forces 13 101 12 [3,1,11,7,0,0,6,9,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step246103 : Forces 13 101 12 [3,1,0,7,11,0,6,9,5,0,8,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step342155 : Forces 13 101 13 [3,1,0,7,0,11,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342156 : Forces 13 101 13 [3,1,12,7,0,11,6,9,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step342157 : Forces 13 101 13 [3,1,0,7,12,11,6,9,5,0,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342158 : Forces 13 101 13 [3,1,0,7,0,11,6,9,5,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step246104 : Forces 13 101 12 [3,1,0,7,0,11,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step342155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342156⟩, True.intro⟩, step342157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246105 : Forces 13 101 12 [3,1,0,7,0,0,6,9,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step161164 : Forces 13 101 11 [3,1,0,7,0,0,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step246101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246102⟩, True.intro⟩, step246103⟩, step246104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96311 : Forces 13 101 10 [3,1,0,7,0,0,6,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161164
  decide +kernel

theorem step96312 : Forces 13 101 10 [3,1,0,7,0,0,6,0,5,9,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step46966 : Forces 13 101 9 [3,1,0,7,0,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96308⟩, True.intro⟩, step96309⟩, step96310⟩, True.intro⟩, step96311⟩, True.intro⟩, step96312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20485 : Forces 13 101 8 [3,1,0,7,0,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46961⟩, True.intro⟩, step46962⟩, step46963⟩, True.intro⟩, step46964⟩, True.intro⟩, step46965⟩, step46966⟩, True.intro⟩
  decide +kernel

theorem step46967 : Forces 13 101 9 [3,1,0,0,7,0,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step161165 : Forces 13 101 11 [3,1,8,0,7,0,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step161166 : Forces 13 101 11 [3,1,8,10,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step246106 : Forces 13 101 12 [3,1,8,0,7,10,6,0,5,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step246107 : Forces 13 101 12 [3,1,8,11,7,10,6,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step246108 : Forces 13 101 12 [3,1,8,0,7,10,6,11,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246109 : Forces 13 101 12 [3,1,8,0,7,10,6,0,5,11,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step430741 : Forces 13 101 15 [3,1,8,0,7,10,6,0,5,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430742 : Forces 13 101 15 [3,1,8,14,7,10,6,0,5,0,11,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step430743 : Forces 13 101 15 [3,1,8,0,7,10,6,14,5,0,11,2] [] Required := by
  refine priced 16 [(1,p 0x19314914a40a51c78c41862082902),(4,p 0x54a5242108)] ?_
  decide +kernel

theorem step443822 : Forces 13 101 16 [3,1,8,0,7,10,6,0,5,14,11,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step443823 : Forces 13 101 16 [3,1,8,15,7,10,6,0,5,14,11,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step450874 : Forces 13 101 19 [3,1,8,0,7,10,6,15,5,14,11,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450875 : Forces 13 101 19 [3,1,8,18,7,10,6,15,5,14,11,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step450471 : Forces 13 101 18 [3,1,8,0,7,10,6,15,5,14,11,2] [] Required := by
  refine splitGap ?_ step450874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449067 : Forces 13 101 17 [3,1,8,0,7,10,6,15,5,14,11,2] [] Required := by
  refine advance 4 6 ?_ step450471
  decide +kernel

theorem step443824 : Forces 13 101 16 [3,1,8,0,7,10,6,15,5,14,11,2] [] Required := by
  refine advance 5 7 ?_ step449067
  decide +kernel

theorem step430744 : Forces 13 101 15 [3,1,8,0,7,10,6,0,5,14,11,2] [] Required := by
  refine splitGap ?_ step443822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400365 : Forces 13 101 14 [3,1,8,0,7,10,6,0,5,0,11,2] [] Required := by
  refine splitGap ?_ step430741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430743⟩, True.intro⟩, step430744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342159 : Forces 13 101 13 [3,1,8,0,7,10,6,0,5,0,11,2] [] Required := by
  refine advance 10 12 ?_ step400365
  decide +kernel

theorem step246110 : Forces 13 101 12 [3,1,8,0,7,10,6,0,5,0,11,2] [] Required := by
  refine advance 0 3 ?_ step342159
  decide +kernel

theorem step161167 : Forces 13 101 11 [3,1,8,0,7,10,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step246106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246108⟩, True.intro⟩, step246109⟩, step246110⟩, True.intro⟩
  decide +kernel

theorem step161168 : Forces 13 101 11 [3,1,8,0,7,0,6,10,5,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0x32c98a48c520528e4c931468a41852082902),(682,p 0x32c98a48a520528e4c831468a41852082902),(227,p 0xcaa52923c63142108),(1591,p 0xc94a5063182108),(228,p 0x64a528318c)] ?_
  decide +kernel

theorem step161169 : Forces 13 101 11 [3,1,8,0,7,0,6,0,5,10,0,2] [] Required := by
  refine priced 9998 [(882,p 0x3262d431692a520e4c831468a41852082902),(294,p 0x3262d431692a4a0e44731458a41852082102),(295,p 0x18b588420318c),(1176,p 0xc5ac318c)] ?_
  decide +kernel

theorem step161170 : Forces 13 101 11 [3,1,8,0,7,0,6,0,5,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step96313 : Forces 13 101 10 [3,1,8,0,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step161165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161166⟩, True.intro⟩, step161167⟩, True.intro⟩, step161168⟩, True.intro⟩, step161169⟩, step161170⟩, True.intro⟩
  decide +kernel

theorem step46968 : Forces 13 101 9 [3,1,8,0,7,0,6,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step96313
  decide +kernel

theorem step46969 : Forces 13 101 9 [3,1,0,8,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step96314 : Forces 13 101 10 [3,1,0,0,7,8,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step96315 : Forces 13 101 10 [3,1,9,0,7,8,6,0,5,0,0,2] [] Required := by
  refine priced 9999 [(769,p 0x32c98a497290712830941478c41862082902),(769,p 0x32a94a4884202108),(770,p 0x64a5284210),(769,p 0x325294)] ?_
  decide +kernel

theorem step96316 : Forces 13 101 10 [3,1,0,9,7,8,6,0,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step96317 : Forces 13 101 10 [3,1,0,0,7,8,6,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step96318 : Forces 13 101 10 [3,1,0,0,7,8,6,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step161171 : Forces 13 101 11 [3,1,0,0,7,8,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step161172 : Forces 13 101 11 [3,1,10,0,7,8,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342160 : Forces 13 101 13 [3,1,0,10,7,8,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342161 : Forces 13 101 13 [3,1,12,10,7,8,6,0,5,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step342162 : Forces 13 101 13 [3,1,0,10,7,8,6,12,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step342163 : Forces 13 101 13 [3,1,0,10,7,8,6,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step246111 : Forces 13 101 12 [3,1,0,10,7,8,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step342160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342162⟩, True.intro⟩, step342163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161173 : Forces 13 101 11 [3,1,0,10,7,8,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step246111
  decide +kernel

theorem step161174 : Forces 13 101 11 [3,1,0,0,7,8,6,10,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161175 : Forces 13 101 11 [3,1,0,0,7,8,6,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96319 : Forces 13 101 10 [3,1,0,0,7,8,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step161171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161172⟩, step161173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161174⟩, True.intro⟩, step161175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46970 : Forces 13 101 9 [3,1,0,0,7,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step96314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96315⟩, step96316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96317⟩, True.intro⟩, step96318⟩, step96319⟩, True.intro⟩
  decide +kernel

theorem step46971 : Forces 13 101 9 [3,1,0,0,7,0,6,8,5,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step96320 : Forces 13 101 10 [3,1,0,0,7,0,6,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96321 : Forces 13 101 10 [3,1,9,0,7,0,6,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step96322 : Forces 13 101 10 [3,1,0,9,7,0,6,0,5,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316932520e4c831439882c518828c2),(444,p 0x3262d431692a4a0e44731439882c518828c2),(889,p 0xb5ac318c)] ?_
  decide +kernel

theorem step161176 : Forces 13 101 11 [3,1,0,0,7,9,6,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161177 : Forces 13 101 11 [3,1,10,0,7,9,6,0,5,8,0,2] [] Required := by
  refine priced 9998 [(714,p 0x19316a18b495290712830941478c41862082902),(1429,p 0x18b5884202108),(1428,p 0xc5ac4210)] ?_
  decide +kernel

theorem step161178 : Forces 13 101 11 [3,1,0,10,7,9,6,0,5,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step161179 : Forces 13 101 11 [3,1,0,0,7,9,6,10,5,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step161180 : Forces 13 101 11 [3,1,0,0,7,9,6,0,5,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step96323 : Forces 13 101 10 [3,1,0,0,7,9,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step161176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161177⟩, step161178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161179⟩, True.intro⟩, True.intro⟩, step161180⟩, True.intro⟩
  decide +kernel

theorem step96324 : Forces 13 101 10 [3,1,0,0,7,0,6,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96325 : Forces 13 101 10 [3,1,0,0,7,0,6,0,5,8,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46972 : Forces 13 101 9 [3,1,0,0,7,0,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step96320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96321⟩, step96322⟩, True.intro⟩, step96323⟩, True.intro⟩, step96324⟩, True.intro⟩, True.intro⟩, step96325⟩, True.intro⟩
  decide +kernel

theorem step96326 : Forces 13 101 10 [3,1,0,0,7,0,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96327 : Forces 13 101 10 [3,1,9,0,7,0,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246112 : Forces 13 101 12 [3,1,0,9,7,0,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246113 : Forces 13 101 12 [3,1,11,9,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step342164 : Forces 13 101 13 [3,1,0,9,7,11,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342165 : Forces 13 101 13 [3,1,12,9,7,11,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step342166 : Forces 13 101 13 [3,1,0,9,7,11,6,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342167 : Forces 13 101 13 [3,1,0,9,7,11,6,0,5,12,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246114 : Forces 13 101 12 [3,1,0,9,7,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342166⟩, True.intro⟩, step342167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246115 : Forces 13 101 12 [3,1,0,9,7,0,6,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246116 : Forces 13 101 12 [3,1,0,9,7,0,6,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161181 : Forces 13 101 11 [3,1,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246113⟩, True.intro⟩, True.intro⟩, step246114⟩, True.intro⟩, step246115⟩, True.intro⟩, step246116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96328 : Forces 13 101 10 [3,1,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161181
  decide +kernel

theorem step246117 : Forces 13 101 12 [3,1,0,0,7,9,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step246118 : Forces 13 101 12 [3,1,11,0,7,9,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step342168 : Forces 13 101 13 [3,1,0,11,7,9,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342169 : Forces 13 101 13 [3,1,12,11,7,9,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342170 : Forces 13 101 13 [3,1,0,11,7,9,6,12,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342171 : Forces 13 101 13 [3,1,0,11,7,9,6,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step246119 : Forces 13 101 12 [3,1,0,11,7,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342170⟩, True.intro⟩, step342171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246120 : Forces 13 101 12 [3,1,0,0,7,9,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246121 : Forces 13 101 12 [3,1,0,0,7,9,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161182 : Forces 13 101 11 [3,1,0,0,7,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246118⟩, step246119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246120⟩, True.intro⟩, step246121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96329 : Forces 13 101 10 [3,1,0,0,7,9,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161182
  decide +kernel

theorem step96330 : Forces 13 101 10 [3,1,0,0,7,0,6,9,5,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step246122 : Forces 13 101 12 [3,1,0,0,7,0,6,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step246123 : Forces 13 101 12 [3,1,11,0,7,0,6,0,5,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step342172 : Forces 13 101 13 [3,1,0,11,7,0,6,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step342173 : Forces 13 101 13 [3,1,12,11,7,0,6,0,5,9,8,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step342174 : Forces 13 101 13 [3,1,0,11,7,12,6,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step342175 : Forces 13 101 13 [3,1,0,11,7,0,6,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step246124 : Forces 13 101 12 [3,1,0,11,7,0,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step342172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342173⟩, True.intro⟩, True.intro⟩, step342174⟩, True.intro⟩, step342175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246125 : Forces 13 101 12 [3,1,0,0,7,11,6,0,5,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step246126 : Forces 13 101 12 [3,1,0,0,7,0,6,11,5,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161183 : Forces 13 101 11 [3,1,0,0,7,0,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step246122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246123⟩, step246124⟩, True.intro⟩, step246125⟩, True.intro⟩, step246126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96331 : Forces 13 101 10 [3,1,0,0,7,0,6,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step161183
  decide +kernel

theorem step46973 : Forces 13 101 9 [3,1,0,0,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96327⟩, step96328⟩, True.intro⟩, step96329⟩, True.intro⟩, step96330⟩, True.intro⟩, step96331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20486 : Forces 13 101 8 [3,1,0,0,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46968⟩, step46969⟩, True.intro⟩, step46970⟩, True.intro⟩, step46971⟩, True.intro⟩, step46972⟩, step46973⟩, True.intro⟩
  decide +kernel

theorem step46974 : Forces 13 101 9 [3,1,0,0,0,7,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step46975 : Forces 13 101 9 [3,1,8,0,0,7,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(256,p 0x659314932520e29062678e41872083102),(513,p 0x65931492a4a0e25061e68841842082102),(257,p 0x6592d49264a0e21061e58841842082102),(512,p 0xcaa529221081a2108),(1283,p 0x3252942108162108)] ?_
  decide +kernel

theorem step46976 : Forces 13 101 9 [3,1,0,8,0,7,6,0,5,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step96332 : Forces 13 101 10 [3,1,0,0,8,7,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step96333 : Forces 13 101 10 [3,1,9,0,8,7,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step96334 : Forces 13 101 10 [3,1,0,9,8,7,6,0,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step96335 : Forces 13 101 10 [3,1,0,0,8,7,6,9,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step161184 : Forces 13 101 11 [3,1,0,0,8,7,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161185 : Forces 13 101 11 [3,1,10,0,8,7,6,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step161186 : Forces 13 101 11 [3,1,0,10,8,7,6,0,5,9,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step161187 : Forces 13 101 11 [3,1,0,0,8,7,6,10,5,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161188 : Forces 13 101 11 [3,1,0,0,8,7,6,0,5,9,10,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96336 : Forces 13 101 10 [3,1,0,0,8,7,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step161184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161185⟩, step161186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161187⟩, True.intro⟩, True.intro⟩, step161188⟩, True.intro⟩
  decide +kernel

theorem step161189 : Forces 13 101 11 [3,1,0,0,8,7,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step161190 : Forces 13 101 11 [3,1,10,0,8,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342176 : Forces 13 101 13 [3,1,0,10,8,7,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342177 : Forces 13 101 13 [3,1,12,10,8,7,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step342178 : Forces 13 101 13 [3,1,0,10,8,7,6,12,5,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342179 : Forces 13 101 13 [3,1,0,10,8,7,6,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step246127 : Forces 13 101 12 [3,1,0,10,8,7,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step342176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342178⟩, True.intro⟩, step342179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161191 : Forces 13 101 11 [3,1,0,10,8,7,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step246127
  decide +kernel

theorem step161192 : Forces 13 101 11 [3,1,0,0,8,7,6,10,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161193 : Forces 13 101 11 [3,1,0,0,8,7,6,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96337 : Forces 13 101 10 [3,1,0,0,8,7,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step161189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161190⟩, step161191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161192⟩, True.intro⟩, step161193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46977 : Forces 13 101 9 [3,1,0,0,8,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step96332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96333⟩, step96334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96335⟩, True.intro⟩, step96336⟩, step96337⟩, True.intro⟩
  decide +kernel

theorem step46978 : Forces 13 101 9 [3,1,0,0,0,7,6,8,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step46979 : Forces 13 101 9 [3,1,0,0,0,7,6,0,5,8,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step96338 : Forces 13 101 10 [3,1,0,0,0,7,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step96339 : Forces 13 101 10 [3,1,9,0,0,7,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246128 : Forces 13 101 12 [3,1,0,9,0,7,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246129 : Forces 13 101 12 [3,1,11,9,0,7,6,0,5,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x64c524a92838941878c520528c2944)] ?_
  decide +kernel

theorem step342180 : Forces 13 101 13 [3,1,0,9,11,7,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342181 : Forces 13 101 13 [3,1,12,9,11,7,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step342182 : Forces 13 101 13 [3,1,0,9,11,7,6,12,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342183 : Forces 13 101 13 [3,1,0,9,11,7,6,0,5,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step246130 : Forces 13 101 12 [3,1,0,9,11,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342182⟩, True.intro⟩, step342183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246131 : Forces 13 101 12 [3,1,0,9,0,7,6,11,5,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step246132 : Forces 13 101 12 [3,1,0,9,0,7,6,0,5,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step161194 : Forces 13 101 11 [3,1,0,9,0,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246129⟩, True.intro⟩, step246130⟩, True.intro⟩, True.intro⟩, step246131⟩, True.intro⟩, step246132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96340 : Forces 13 101 10 [3,1,0,9,0,7,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161194
  decide +kernel

theorem step246133 : Forces 13 101 12 [3,1,0,0,9,7,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step246134 : Forces 13 101 12 [3,1,11,0,9,7,6,0,5,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step342184 : Forces 13 101 13 [3,1,0,11,9,7,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342185 : Forces 13 101 13 [3,1,12,11,9,7,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step342186 : Forces 13 101 13 [3,1,0,11,9,7,6,12,5,0,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342187 : Forces 13 101 13 [3,1,0,11,9,7,6,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step246135 : Forces 13 101 12 [3,1,0,11,9,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342186⟩, True.intro⟩, step342187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246136 : Forces 13 101 12 [3,1,0,0,9,7,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246137 : Forces 13 101 12 [3,1,0,0,9,7,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161195 : Forces 13 101 11 [3,1,0,0,9,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246134⟩, step246135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246136⟩, True.intro⟩, step246137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96341 : Forces 13 101 10 [3,1,0,0,9,7,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161195
  decide +kernel

theorem step96342 : Forces 13 101 10 [3,1,0,0,0,7,6,9,5,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96343 : Forces 13 101 10 [3,1,0,0,0,7,6,0,5,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46980 : Forces 13 101 9 [3,1,0,0,0,7,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96339⟩, step96340⟩, step96341⟩, True.intro⟩, True.intro⟩, step96342⟩, True.intro⟩, step96343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20487 : Forces 13 101 8 [3,1,0,0,0,7,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46975⟩, step46976⟩, step46977⟩, True.intro⟩, True.intro⟩, step46978⟩, True.intro⟩, step46979⟩, step46980⟩, True.intro⟩
  decide +kernel

theorem step20488 : Forces 13 101 8 [3,1,0,0,0,0,6,7,5,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step20489 : Forces 13 101 8 [3,1,0,0,0,0,6,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4a9283913cd24418820c2)] ?_
  decide +kernel

end Pure13L101
