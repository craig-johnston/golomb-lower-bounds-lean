import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step136314 : Forces 13 101 11 [1,5,0,8,3,0,4,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step136315 : Forces 13 101 11 [1,5,10,8,3,0,4,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step136316 : Forces 13 101 11 [1,5,0,8,3,10,4,0,0,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step305859 : Forces 13 101 13 [1,5,0,8,3,0,4,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305860 : Forces 13 101 13 [1,5,12,8,3,0,4,10,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step305861 : Forces 13 101 13 [1,5,0,8,3,12,4,10,0,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0x32c98940a49c4a4c34518828c2),(172,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step305862 : Forces 13 101 13 [1,5,0,8,3,0,4,10,12,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48b520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step378676 : Forces 13 101 14 [1,5,0,8,3,0,4,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378677 : Forces 13 101 14 [1,5,13,8,3,0,4,10,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step378678 : Forces 13 101 14 [1,5,0,8,3,13,4,10,0,12,7,2] [] Required := by
  refine priced 10003 [(256,p 0xc98940b49c4a4c34518828c2),(513,p 0xc94940a49c4a4c34518828c2),(257,p 0xc94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step438929 : Forces 13 101 16 [1,5,0,8,3,0,4,10,13,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438930 : Forces 13 101 16 [1,5,15,8,3,0,4,10,13,12,7,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step438931 : Forces 13 101 16 [1,5,0,8,3,15,4,10,13,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step419260 : Forces 13 101 15 [1,5,0,8,3,0,4,10,13,12,7,2] [] Required := by
  refine splitGap ?_ step438929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438930⟩, True.intro⟩, True.intro⟩, step438931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378679 : Forces 13 101 14 [1,5,0,8,3,0,4,10,13,12,7,2] [] Required := by
  refine advance 6 8 ?_ step419260
  decide +kernel

theorem step305863 : Forces 13 101 13 [1,5,0,8,3,0,4,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step378676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378677⟩, True.intro⟩, True.intro⟩, step378678⟩, True.intro⟩, True.intro⟩, step378679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213099 : Forces 13 101 12 [1,5,0,8,3,0,4,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step305859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305860⟩, True.intro⟩, True.intro⟩, step305861⟩, True.intro⟩, True.intro⟩, step305862⟩, step305863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136317 : Forces 13 101 11 [1,5,0,8,3,0,4,10,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step213099
  decide +kernel

theorem step305864 : Forces 13 101 13 [1,5,0,8,3,0,4,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305865 : Forces 13 101 13 [1,5,12,8,3,0,4,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step305866 : Forces 13 101 13 [1,5,0,8,3,12,4,0,10,0,7,2] [] Required := by
  refine priced 10006 [(556,p 0xc98a49931071283094144a083c718838c2),(185,p 0x64c5249928388418420a2c518828c2)] ?_
  decide +kernel

theorem step378680 : Forces 13 101 14 [1,5,0,8,3,0,4,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378681 : Forces 13 101 14 [1,5,13,8,3,0,4,12,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step378682 : Forces 13 101 14 [1,5,0,8,3,13,4,12,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step378683 : Forces 13 101 14 [1,5,0,8,3,0,4,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step305867 : Forces 13 101 13 [1,5,0,8,3,0,4,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step378680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378681⟩, True.intro⟩, True.intro⟩, step378682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378684 : Forces 13 101 14 [1,5,0,8,3,0,4,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378685 : Forces 13 101 14 [1,5,13,8,3,0,4,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step419261 : Forces 13 101 15 [1,5,0,8,3,13,4,0,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419262 : Forces 13 101 15 [1,5,14,8,3,13,4,0,10,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step419263 : Forces 13 101 15 [1,5,0,8,3,13,4,14,10,12,7,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step378686 : Forces 13 101 14 [1,5,0,8,3,13,4,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step419261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419264 : Forces 13 101 15 [1,5,0,8,3,0,4,13,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419265 : Forces 13 101 15 [1,5,14,8,3,0,4,13,10,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step419266 : Forces 13 101 15 [1,5,0,8,3,14,4,13,10,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step378687 : Forces 13 101 14 [1,5,0,8,3,0,4,13,10,12,7,2] [] Required := by
  refine splitGap ?_ step419264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419265⟩, True.intro⟩, True.intro⟩, step419266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305868 : Forces 13 101 13 [1,5,0,8,3,0,4,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step378684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378685⟩, True.intro⟩, True.intro⟩, step378686⟩, True.intro⟩, step378687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213100 : Forces 13 101 12 [1,5,0,8,3,0,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step305864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305865⟩, True.intro⟩, True.intro⟩, step305866⟩, True.intro⟩, step305867⟩, True.intro⟩, step305868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136318 : Forces 13 101 11 [1,5,0,8,3,0,4,0,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step213100
  decide +kernel

theorem step305869 : Forces 13 101 13 [1,5,0,8,3,0,4,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305870 : Forces 13 101 13 [1,5,12,8,3,0,4,0,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step305871 : Forces 13 101 13 [1,5,0,8,3,12,4,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step378688 : Forces 13 101 14 [1,5,0,8,3,0,4,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378689 : Forces 13 101 14 [1,5,13,8,3,0,4,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378690 : Forces 13 101 14 [1,5,0,8,3,13,4,12,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step419267 : Forces 13 101 15 [1,5,0,8,3,0,4,12,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419268 : Forces 13 101 15 [1,5,14,8,3,0,4,12,13,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step419269 : Forces 13 101 15 [1,5,0,8,3,14,4,12,13,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378691 : Forces 13 101 14 [1,5,0,8,3,0,4,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step419267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419268⟩, True.intro⟩, True.intro⟩, step419269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305872 : Forces 13 101 13 [1,5,0,8,3,0,4,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step378688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378689⟩, True.intro⟩, True.intro⟩, step378690⟩, True.intro⟩, True.intro⟩, step378691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378692 : Forces 13 101 14 [1,5,0,8,3,0,4,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378693 : Forces 13 101 14 [1,5,13,8,3,0,4,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378694 : Forces 13 101 14 [1,5,0,8,3,13,4,0,12,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step378695 : Forces 13 101 14 [1,5,0,8,3,0,4,13,12,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step305873 : Forces 13 101 13 [1,5,0,8,3,0,4,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step378692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378693⟩, True.intro⟩, True.intro⟩, step378694⟩, True.intro⟩, step378695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213101 : Forces 13 101 12 [1,5,0,8,3,0,4,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step305869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305870⟩, True.intro⟩, True.intro⟩, step305871⟩, True.intro⟩, step305872⟩, step305873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136319 : Forces 13 101 11 [1,5,0,8,3,0,4,0,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step213101
  decide +kernel

theorem step76223 : Forces 13 101 10 [1,5,0,8,3,0,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step136314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136315⟩, True.intro⟩, True.intro⟩, step136316⟩, True.intro⟩, step136317⟩, step136318⟩, step136319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35905 : Forces 13 101 9 [1,5,0,8,3,0,4,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76223
  decide +kernel

theorem step136320 : Forces 13 101 11 [1,5,0,0,3,8,4,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step136321 : Forces 13 101 11 [1,5,10,0,3,8,4,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 7 15 ?_
  decide +kernel

theorem step136322 : Forces 13 101 11 [1,5,0,10,3,8,4,0,0,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step136323 : Forces 13 101 11 [1,5,0,0,3,8,4,10,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step378696 : Forces 13 101 14 [1,5,0,0,3,8,4,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step378697 : Forces 13 101 14 [1,5,13,0,3,8,4,0,10,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x529444841c2908)] ?_
  decide +kernel

theorem step378698 : Forces 13 101 14 [1,5,0,13,3,8,4,0,10,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x529444841c18c6),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step378699 : Forces 13 101 14 [1,5,0,0,3,8,4,13,10,0,7,2] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419270 : Forces 13 101 15 [1,5,0,0,3,8,4,0,10,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step419271 : Forces 13 101 15 [1,5,14,0,3,8,4,0,10,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step419272 : Forces 13 101 15 [1,5,0,14,3,8,4,0,10,13,7,2] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step419273 : Forces 13 101 15 [1,5,0,0,3,8,4,14,10,13,7,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step378700 : Forces 13 101 14 [1,5,0,0,3,8,4,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step419270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419271⟩, step419272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305874 : Forces 13 101 13 [1,5,0,0,3,8,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step378696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378697⟩, step378698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378699⟩, True.intro⟩, step378700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213102 : Forces 13 101 12 [1,5,0,0,3,8,4,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step305874
  decide +kernel

theorem step136324 : Forces 13 101 11 [1,5,0,0,3,8,4,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213102
  decide +kernel

theorem step136325 : Forces 13 101 11 [1,5,0,0,3,8,4,0,0,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x4c84202908),(1667,p 0x264210)] ?_
  decide +kernel

theorem step76224 : Forces 13 101 10 [1,5,0,0,3,8,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step136320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136321⟩, step136322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136323⟩, step136324⟩, step136325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35906 : Forces 13 101 9 [1,5,0,0,3,8,4,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76224
  decide +kernel

theorem step136326 : Forces 13 101 11 [1,5,0,0,3,0,4,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213103 : Forces 13 101 12 [1,5,10,0,3,0,4,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213104 : Forces 13 101 12 [1,5,10,11,3,0,4,8,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213105 : Forces 13 101 12 [1,5,10,0,3,11,4,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step378701 : Forces 13 101 14 [1,5,10,0,3,0,4,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378702 : Forces 13 101 14 [1,5,10,13,3,0,4,8,11,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step378703 : Forces 13 101 14 [1,5,10,0,3,13,4,8,11,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step419274 : Forces 13 101 15 [1,5,10,0,3,0,4,8,11,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step419275 : Forces 13 101 15 [1,5,10,14,3,0,4,8,11,13,7,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step419276 : Forces 13 101 15 [1,5,10,0,3,14,4,8,11,13,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step378704 : Forces 13 101 14 [1,5,10,0,3,0,4,8,11,13,7,2] [] Required := by
  refine splitGap ?_ step419274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419275⟩, True.intro⟩, step419276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305875 : Forces 13 101 13 [1,5,10,0,3,0,4,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step378701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378702⟩, True.intro⟩, step378703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213106 : Forces 13 101 12 [1,5,10,0,3,0,4,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step305875
  decide +kernel

theorem step378705 : Forces 13 101 14 [1,5,10,0,3,0,4,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378706 : Forces 13 101 14 [1,5,10,13,3,0,4,8,0,11,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step378707 : Forces 13 101 14 [1,5,10,0,3,13,4,8,0,11,7,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step419277 : Forces 13 101 15 [1,5,10,0,3,0,4,8,13,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step419278 : Forces 13 101 15 [1,5,10,14,3,0,4,8,13,11,7,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step419279 : Forces 13 101 15 [1,5,10,0,3,14,4,8,13,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step378708 : Forces 13 101 14 [1,5,10,0,3,0,4,8,13,11,7,2] [] Required := by
  refine splitGap ?_ step419277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419278⟩, True.intro⟩, step419279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305876 : Forces 13 101 13 [1,5,10,0,3,0,4,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step378705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378706⟩, True.intro⟩, step378707⟩, True.intro⟩, True.intro⟩, step378708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213107 : Forces 13 101 12 [1,5,10,0,3,0,4,8,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step305876
  decide +kernel

theorem step136327 : Forces 13 101 11 [1,5,10,0,3,0,4,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step213103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213104⟩, True.intro⟩, step213105⟩, True.intro⟩, True.intro⟩, step213106⟩, step213107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213108 : Forces 13 101 12 [1,5,0,10,3,0,4,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step213109 : Forces 13 101 12 [1,5,11,10,3,0,4,8,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213110 : Forces 13 101 12 [1,5,0,10,3,11,4,8,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1964b4a04a4e34518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step213111 : Forces 13 101 12 [1,5,0,10,3,0,4,8,11,0,7,2] [] Required := by
  refine priced 10002 [(182,p 0xc98a48c520628e4c9314418834518828c2),(182,p 0xc98a48c5205a8e4c931441882c518828c2),(727,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step419280 : Forces 13 101 15 [1,5,0,10,3,0,4,8,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419281 : Forces 13 101 15 [1,5,14,10,3,0,4,8,0,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step419282 : Forces 13 101 15 [1,5,0,10,3,14,4,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step438932 : Forces 13 101 16 [1,5,0,10,3,0,4,8,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438933 : Forces 13 101 16 [1,5,15,10,3,0,4,8,14,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438934 : Forces 13 101 16 [1,5,0,10,3,15,4,8,14,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step419283 : Forces 13 101 15 [1,5,0,10,3,0,4,8,14,11,7,2] [] Required := by
  refine splitGap ?_ step438932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438933⟩, True.intro⟩, True.intro⟩, step438934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378709 : Forces 13 101 14 [1,5,0,10,3,0,4,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step419280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419281⟩, True.intro⟩, True.intro⟩, step419282⟩, True.intro⟩, True.intro⟩, step419283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305877 : Forces 13 101 13 [1,5,0,10,3,0,4,8,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step378709
  decide +kernel

theorem step213112 : Forces 13 101 12 [1,5,0,10,3,0,4,8,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step305877
  decide +kernel

theorem step136328 : Forces 13 101 11 [1,5,0,10,3,0,4,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step213108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213109⟩, True.intro⟩, True.intro⟩, step213110⟩, True.intro⟩, True.intro⟩, step213111⟩, step213112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136329 : Forces 13 101 11 [1,5,0,0,3,10,4,8,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step213113 : Forces 13 101 12 [1,5,0,0,3,0,4,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step378710 : Forces 13 101 14 [1,5,11,0,3,0,4,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378711 : Forces 13 101 14 [1,5,11,13,3,0,4,8,10,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step378712 : Forces 13 101 14 [1,5,11,0,3,13,4,8,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step378713 : Forces 13 101 14 [1,5,11,0,3,0,4,8,10,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step305878 : Forces 13 101 13 [1,5,11,0,3,0,4,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step378710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378711⟩, True.intro⟩, step378712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213114 : Forces 13 101 12 [1,5,11,0,3,0,4,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step305878
  decide +kernel

theorem step378714 : Forces 13 101 14 [1,5,0,11,3,0,4,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378715 : Forces 13 101 14 [1,5,13,11,3,0,4,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step378716 : Forces 13 101 14 [1,5,0,11,3,13,4,8,10,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step378717 : Forces 13 101 14 [1,5,0,11,3,0,4,8,10,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step305879 : Forces 13 101 13 [1,5,0,11,3,0,4,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step378714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378715⟩, True.intro⟩, True.intro⟩, step378716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213115 : Forces 13 101 12 [1,5,0,11,3,0,4,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step305879
  decide +kernel

theorem step213116 : Forces 13 101 12 [1,5,0,0,3,11,4,8,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step213117 : Forces 13 101 12 [1,5,0,0,3,0,4,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step136330 : Forces 13 101 11 [1,5,0,0,3,0,4,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step213113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213114⟩, step213115⟩, True.intro⟩, step213116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213118 : Forces 13 101 12 [1,5,0,0,3,0,4,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213119 : Forces 13 101 12 [1,5,11,0,3,0,4,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step378718 : Forces 13 101 14 [1,5,0,11,3,0,4,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378719 : Forces 13 101 14 [1,5,13,11,3,0,4,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378720 : Forces 13 101 14 [1,5,0,11,3,13,4,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step378721 : Forces 13 101 14 [1,5,0,11,3,0,4,8,13,10,7,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305880 : Forces 13 101 13 [1,5,0,11,3,0,4,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step378718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378719⟩, True.intro⟩, True.intro⟩, step378720⟩, True.intro⟩, True.intro⟩, step378721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213120 : Forces 13 101 12 [1,5,0,11,3,0,4,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step305880
  decide +kernel

theorem step213121 : Forces 13 101 12 [1,5,0,0,3,11,4,8,0,10,7,2] [] Required := by
  refine priced 9 [(2,p 0xa92940d1c318818c2),(1,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step213122 : Forces 13 101 12 [1,5,0,0,3,0,4,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step136331 : Forces 13 101 11 [1,5,0,0,3,0,4,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step213118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213119⟩, step213120⟩, True.intro⟩, step213121⟩, True.intro⟩, True.intro⟩, step213122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76225 : Forces 13 101 10 [1,5,0,0,3,0,4,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step136326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136327⟩, step136328⟩, True.intro⟩, step136329⟩, True.intro⟩, True.intro⟩, step136330⟩, step136331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35907 : Forces 13 101 9 [1,5,0,0,3,0,4,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76225
  decide +kernel

theorem step136332 : Forces 13 101 11 [1,5,0,0,3,0,4,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213123 : Forces 13 101 12 [1,5,10,0,3,0,4,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213124 : Forces 13 101 12 [1,5,10,11,3,0,4,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step213125 : Forces 13 101 12 [1,5,10,0,3,11,4,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step213126 : Forces 13 101 12 [1,5,10,0,3,0,4,11,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step305881 : Forces 13 101 13 [1,5,10,0,3,0,4,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305882 : Forces 13 101 13 [1,5,10,12,3,0,4,0,8,11,7,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step305883 : Forces 13 101 13 [1,5,10,0,3,12,4,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step305884 : Forces 13 101 13 [1,5,10,0,3,0,4,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step213127 : Forces 13 101 12 [1,5,10,0,3,0,4,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step305881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305882⟩, True.intro⟩, step305883⟩, True.intro⟩, step305884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136333 : Forces 13 101 11 [1,5,10,0,3,0,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step213123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213124⟩, True.intro⟩, step213125⟩, True.intro⟩, step213126⟩, True.intro⟩, step213127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213128 : Forces 13 101 12 [1,5,0,10,3,0,4,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213129 : Forces 13 101 12 [1,5,11,10,3,0,4,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step305885 : Forces 13 101 13 [1,5,0,10,3,11,4,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step305886 : Forces 13 101 13 [1,5,12,10,3,11,4,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step305887 : Forces 13 101 13 [1,5,0,10,3,11,4,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step446902 : Forces 13 101 17 [1,5,0,10,3,11,4,0,8,12,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446903 : Forces 13 101 17 [1,5,16,10,3,11,4,0,8,12,7,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step446904 : Forces 13 101 17 [1,5,0,10,3,11,4,16,8,12,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step438935 : Forces 13 101 16 [1,5,0,10,3,11,4,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step446902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419284 : Forces 13 101 15 [1,5,0,10,3,11,4,0,8,12,7,2] [] Required := by
  refine advance 5 7 ?_ step438935
  decide +kernel

theorem step378722 : Forces 13 101 14 [1,5,0,10,3,11,4,0,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step419284
  decide +kernel

theorem step305888 : Forces 13 101 13 [1,5,0,10,3,11,4,0,8,12,7,2] [] Required := by
  refine advance 3 5 ?_ step378722
  decide +kernel

theorem step213130 : Forces 13 101 12 [1,5,0,10,3,11,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step305885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305887⟩, True.intro⟩, step305888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305889 : Forces 13 101 13 [1,5,0,10,3,0,4,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305890 : Forces 13 101 13 [1,5,12,10,3,0,4,11,8,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e4483143988)] ?_
  decide +kernel

theorem step305891 : Forces 13 101 13 [1,5,0,10,3,12,4,11,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step305892 : Forces 13 101 13 [1,5,0,10,3,0,4,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step213131 : Forces 13 101 12 [1,5,0,10,3,0,4,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step305889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305890⟩, True.intro⟩, True.intro⟩, step305891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305893 : Forces 13 101 13 [1,5,0,10,3,0,4,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305894 : Forces 13 101 13 [1,5,12,10,3,0,4,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step305895 : Forces 13 101 13 [1,5,0,10,3,12,4,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step305896 : Forces 13 101 13 [1,5,0,10,3,0,4,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step213132 : Forces 13 101 12 [1,5,0,10,3,0,4,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step305893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305894⟩, True.intro⟩, True.intro⟩, step305895⟩, True.intro⟩, step305896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136334 : Forces 13 101 11 [1,5,0,10,3,0,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step213128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213129⟩, True.intro⟩, True.intro⟩, step213130⟩, True.intro⟩, step213131⟩, True.intro⟩, step213132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213133 : Forces 13 101 12 [1,5,0,0,3,10,4,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step213134 : Forces 13 101 12 [1,5,11,0,3,10,4,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step213135 : Forces 13 101 12 [1,5,0,11,3,10,4,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step213136 : Forces 13 101 12 [1,5,0,0,3,10,4,11,8,0,7,2] [] Required := by
  refine priced 10000 [(625,p 0x326292314814a39134518828c2),(833,p 0xc94a48b1c318818c2),(417,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step305897 : Forces 13 101 13 [1,5,0,0,3,10,4,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step305898 : Forces 13 101 13 [1,5,12,0,3,10,4,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step446905 : Forces 13 101 17 [1,5,0,12,3,10,4,0,8,11,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446906 : Forces 13 101 17 [1,5,16,12,3,10,4,0,8,11,7,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step446907 : Forces 13 101 17 [1,5,0,12,3,10,4,16,8,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step438936 : Forces 13 101 16 [1,5,0,12,3,10,4,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step446905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419285 : Forces 13 101 15 [1,5,0,12,3,10,4,0,8,11,7,2] [] Required := by
  refine advance 3 5 ?_ step438936
  decide +kernel

theorem step378723 : Forces 13 101 14 [1,5,0,12,3,10,4,0,8,11,7,2] [] Required := by
  refine advance 5 7 ?_ step419285
  decide +kernel

theorem step305899 : Forces 13 101 13 [1,5,0,12,3,10,4,0,8,11,7,2] [] Required := by
  refine advance 4 6 ?_ step378723
  decide +kernel

theorem step305900 : Forces 13 101 13 [1,5,0,0,3,10,4,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step213137 : Forces 13 101 12 [1,5,0,0,3,10,4,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step305897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305898⟩, step305899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136335 : Forces 13 101 11 [1,5,0,0,3,10,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step213133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213134⟩, step213135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213136⟩, True.intro⟩, step213137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213138 : Forces 13 101 12 [1,5,0,0,3,0,4,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step305901 : Forces 13 101 13 [1,5,11,0,3,0,4,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378724 : Forces 13 101 14 [1,5,11,12,3,0,4,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step378725 : Forces 13 101 14 [1,5,11,12,3,13,4,10,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step378726 : Forces 13 101 14 [1,5,11,12,3,0,4,10,8,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step305902 : Forces 13 101 13 [1,5,11,12,3,0,4,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step378724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305903 : Forces 13 101 13 [1,5,11,0,3,12,4,10,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step305904 : Forces 13 101 13 [1,5,11,0,3,0,4,10,8,12,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step213139 : Forces 13 101 12 [1,5,11,0,3,0,4,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step305901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305902⟩, True.intro⟩, step305903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213140 : Forces 13 101 12 [1,5,0,11,3,0,4,10,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213141 : Forces 13 101 12 [1,5,0,0,3,11,4,10,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step213142 : Forces 13 101 12 [1,5,0,0,3,0,4,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step136336 : Forces 13 101 11 [1,5,0,0,3,0,4,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step213138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213139⟩, step213140⟩, True.intro⟩, step213141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213143 : Forces 13 101 12 [1,5,0,0,3,0,4,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213144 : Forces 13 101 12 [1,5,11,0,3,0,4,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step305905 : Forces 13 101 13 [1,5,0,11,3,0,4,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305906 : Forces 13 101 13 [1,5,12,11,3,0,4,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step305907 : Forces 13 101 13 [1,5,0,11,3,12,4,0,8,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step305908 : Forces 13 101 13 [1,5,0,11,3,0,4,12,8,10,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213145 : Forces 13 101 12 [1,5,0,11,3,0,4,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step305905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305906⟩, True.intro⟩, True.intro⟩, step305907⟩, True.intro⟩, step305908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213146 : Forces 13 101 12 [1,5,0,0,3,11,4,0,8,10,7,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step213147 : Forces 13 101 12 [1,5,0,0,3,0,4,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step136337 : Forces 13 101 11 [1,5,0,0,3,0,4,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step213143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213144⟩, step213145⟩, True.intro⟩, step213146⟩, True.intro⟩, step213147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76226 : Forces 13 101 10 [1,5,0,0,3,0,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step136332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136333⟩, step136334⟩, True.intro⟩, step136335⟩, True.intro⟩, step136336⟩, True.intro⟩, step136337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35908 : Forces 13 101 9 [1,5,0,0,3,0,4,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76226
  decide +kernel

theorem step136338 : Forces 13 101 11 [1,5,0,0,3,0,4,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136339 : Forces 13 101 11 [1,5,10,0,3,0,4,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step213148 : Forces 13 101 12 [1,5,0,10,3,0,4,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213149 : Forces 13 101 12 [1,5,11,10,3,0,4,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213150 : Forces 13 101 12 [1,5,0,10,3,11,4,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213151 : Forces 13 101 12 [1,5,0,10,3,0,4,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step305909 : Forces 13 101 13 [1,5,0,10,3,0,4,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305910 : Forces 13 101 13 [1,5,12,10,3,0,4,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step305911 : Forces 13 101 13 [1,5,0,10,3,12,4,0,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305912 : Forces 13 101 13 [1,5,0,10,3,0,4,12,11,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213152 : Forces 13 101 12 [1,5,0,10,3,0,4,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step305909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305910⟩, True.intro⟩, True.intro⟩, step305911⟩, True.intro⟩, step305912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136340 : Forces 13 101 11 [1,5,0,10,3,0,4,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step213148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213149⟩, True.intro⟩, True.intro⟩, step213150⟩, True.intro⟩, step213151⟩, step213152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136341 : Forces 13 101 11 [1,5,0,0,3,10,4,0,0,8,7,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step213153 : Forces 13 101 12 [1,5,0,0,3,0,4,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213154 : Forces 13 101 12 [1,5,11,0,3,0,4,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213155 : Forces 13 101 12 [1,5,0,11,3,0,4,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213156 : Forces 13 101 12 [1,5,0,0,3,11,4,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213157 : Forces 13 101 12 [1,5,0,0,3,0,4,10,11,8,7,2] [] Required := by
  refine priced 10001 [(909,p 0x990628f2c518828c2),(455,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step136342 : Forces 13 101 11 [1,5,0,0,3,0,4,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step213153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213154⟩, step213155⟩, True.intro⟩, step213156⟩, True.intro⟩, True.intro⟩, step213157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213158 : Forces 13 101 12 [1,5,0,0,3,0,4,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213159 : Forces 13 101 12 [1,5,11,0,3,0,4,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305913 : Forces 13 101 13 [1,5,0,11,3,0,4,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305914 : Forces 13 101 13 [1,5,12,11,3,0,4,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step305915 : Forces 13 101 13 [1,5,0,11,3,12,4,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305916 : Forces 13 101 13 [1,5,0,11,3,0,4,12,10,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213160 : Forces 13 101 12 [1,5,0,11,3,0,4,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step305913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305914⟩, True.intro⟩, True.intro⟩, step305915⟩, True.intro⟩, step305916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213161 : Forces 13 101 12 [1,5,0,0,3,11,4,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213162 : Forces 13 101 12 [1,5,0,0,3,0,4,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step136343 : Forces 13 101 11 [1,5,0,0,3,0,4,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step213158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213159⟩, step213160⟩, True.intro⟩, step213161⟩, True.intro⟩, step213162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76227 : Forces 13 101 10 [1,5,0,0,3,0,4,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step136338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136339⟩, step136340⟩, True.intro⟩, step136341⟩, True.intro⟩, step136342⟩, step136343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35909 : Forces 13 101 9 [1,5,0,0,3,0,4,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step76227
  decide +kernel

theorem step7368 : Forces 13 101 7 [1,0,5,0,3,0,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

end Pure13L101
