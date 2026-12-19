import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37754 : Forces 13 101 9 [1,4,0,0,6,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79393 : Forces 13 101 10 [1,4,8,0,6,0,3,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79394 : Forces 13 101 10 [1,4,8,9,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79395 : Forces 13 101 10 [1,4,8,0,6,9,3,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step79396 : Forces 13 101 10 [1,4,8,0,6,0,3,9,7,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step139775 : Forces 13 101 11 [1,4,8,0,6,0,3,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139776 : Forces 13 101 11 [1,4,8,10,6,0,3,0,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step139777 : Forces 13 101 11 [1,4,8,0,6,10,3,0,7,9,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step139778 : Forces 13 101 11 [1,4,8,0,6,0,3,10,7,9,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step139779 : Forces 13 101 11 [1,4,8,0,6,0,3,0,7,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step79397 : Forces 13 101 10 [1,4,8,0,6,0,3,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step139775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139776⟩, True.intro⟩, step139777⟩, True.intro⟩, step139778⟩, True.intro⟩, True.intro⟩, step139779⟩, True.intro⟩
  decide +kernel

theorem step139780 : Forces 13 101 11 [1,4,8,0,6,0,3,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step139781 : Forces 13 101 11 [1,4,8,10,6,0,3,0,7,0,9,2] [] Required := by
  refine priced 10000 [(556,p 0x193149264a0e4473143988),(555,p 0xc94a493250722318a),(1111,p 0xc94a49325071e318a)] ?_
  decide +kernel

theorem step139782 : Forces 13 101 11 [1,4,8,0,6,10,3,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step139783 : Forces 13 101 11 [1,4,8,0,6,0,3,10,7,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step420867 : Forces 13 101 15 [1,4,8,0,6,0,3,0,7,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step420868 : Forces 13 101 15 [1,4,8,14,6,0,3,0,7,10,9,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step420869 : Forces 13 101 15 [1,4,8,0,6,14,3,0,7,10,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step420870 : Forces 13 101 15 [1,4,8,0,6,0,3,14,7,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step381696 : Forces 13 101 14 [1,4,8,0,6,0,3,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step420867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420868⟩, True.intro⟩, step420869⟩, True.intro⟩, step420870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310083 : Forces 13 101 13 [1,4,8,0,6,0,3,0,7,10,9,2] [] Required := by
  refine advance 0 3 ?_ step381696
  decide +kernel

theorem step217096 : Forces 13 101 12 [1,4,8,0,6,0,3,0,7,10,9,2] [] Required := by
  refine advance 1 3 ?_ step310083
  decide +kernel

theorem step139784 : Forces 13 101 11 [1,4,8,0,6,0,3,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step217096
  decide +kernel

theorem step79398 : Forces 13 101 10 [1,4,8,0,6,0,3,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step139780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139781⟩, True.intro⟩, step139782⟩, True.intro⟩, step139783⟩, True.intro⟩, step139784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37755 : Forces 13 101 9 [1,4,8,0,6,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step79393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79394⟩, True.intro⟩, step79395⟩, True.intro⟩, step79396⟩, True.intro⟩, step79397⟩, step79398⟩, True.intro⟩
  decide +kernel

theorem step79399 : Forces 13 101 10 [1,4,0,8,6,0,3,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79400 : Forces 13 101 10 [1,4,9,8,6,0,3,0,7,0,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step79401 : Forces 13 101 10 [1,4,0,8,6,9,3,0,7,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step79402 : Forces 13 101 10 [1,4,0,8,6,0,3,9,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831439882c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step79403 : Forces 13 101 10 [1,4,0,8,6,0,3,0,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step139785 : Forces 13 101 11 [1,4,0,8,6,0,3,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139786 : Forces 13 101 11 [1,4,10,8,6,0,3,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step139787 : Forces 13 101 11 [1,4,0,8,6,10,3,0,7,0,9,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2),(1364,p 0x5294)] ?_
  decide +kernel

theorem step139788 : Forces 13 101 11 [1,4,0,8,6,0,3,10,7,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310084 : Forces 13 101 13 [1,4,0,8,6,0,3,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310085 : Forces 13 101 13 [1,4,12,8,6,0,3,0,7,10,9,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step310086 : Forces 13 101 13 [1,4,0,8,6,12,3,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310087 : Forces 13 101 13 [1,4,0,8,6,0,3,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step217097 : Forces 13 101 12 [1,4,0,8,6,0,3,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step310084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310085⟩, True.intro⟩, True.intro⟩, step310086⟩, True.intro⟩, step310087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139789 : Forces 13 101 11 [1,4,0,8,6,0,3,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step217097
  decide +kernel

theorem step79404 : Forces 13 101 10 [1,4,0,8,6,0,3,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step139785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139786⟩, True.intro⟩, True.intro⟩, step139787⟩, True.intro⟩, step139788⟩, True.intro⟩, step139789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37756 : Forces 13 101 9 [1,4,0,8,6,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step79399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79400⟩, True.intro⟩, True.intro⟩, step79401⟩, True.intro⟩, step79402⟩, True.intro⟩, step79403⟩, step79404⟩, True.intro⟩
  decide +kernel

theorem step79405 : Forces 13 101 10 [1,4,0,0,6,8,3,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step79406 : Forces 13 101 10 [1,4,9,0,6,8,3,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step79407 : Forces 13 101 10 [1,4,0,9,6,8,3,0,7,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step79408 : Forces 13 101 10 [1,4,0,0,6,8,3,9,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step139790 : Forces 13 101 11 [1,4,0,0,6,8,3,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step139791 : Forces 13 101 11 [1,4,10,0,6,8,3,0,7,9,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step139792 : Forces 13 101 11 [1,4,0,10,6,8,3,0,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step139793 : Forces 13 101 11 [1,4,0,0,6,8,3,10,7,9,0,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step381697 : Forces 13 101 14 [1,4,0,0,6,8,3,0,7,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step381698 : Forces 13 101 14 [1,4,13,0,6,8,3,0,7,9,10,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step381699 : Forces 13 101 14 [1,4,0,13,6,8,3,0,7,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step381700 : Forces 13 101 14 [1,4,0,0,6,8,3,13,7,9,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step310088 : Forces 13 101 13 [1,4,0,0,6,8,3,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step381697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381698⟩, step381699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217098 : Forces 13 101 12 [1,4,0,0,6,8,3,0,7,9,10,2] [] Required := by
  refine advance 10 12 ?_ step310088
  decide +kernel

theorem step139794 : Forces 13 101 11 [1,4,0,0,6,8,3,0,7,9,10,2] [] Required := by
  refine advance 5 7 ?_ step217098
  decide +kernel

theorem step79409 : Forces 13 101 10 [1,4,0,0,6,8,3,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step139790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139791⟩, step139792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139793⟩, True.intro⟩, True.intro⟩, step139794⟩, True.intro⟩
  decide +kernel

theorem step79410 : Forces 13 101 10 [1,4,0,0,6,8,3,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37757 : Forces 13 101 9 [1,4,0,0,6,8,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step79405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79406⟩, step79407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79408⟩, True.intro⟩, step79409⟩, step79410⟩, True.intro⟩
  decide +kernel

theorem step37758 : Forces 13 101 9 [1,4,0,0,6,0,3,8,7,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step79411 : Forces 13 101 10 [1,4,0,0,6,0,3,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step139795 : Forces 13 101 11 [1,4,9,0,6,0,3,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139796 : Forces 13 101 11 [1,4,9,10,6,0,3,0,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step139797 : Forces 13 101 11 [1,4,9,0,6,10,3,0,7,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step139798 : Forces 13 101 11 [1,4,9,0,6,0,3,10,7,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step217099 : Forces 13 101 12 [1,4,9,0,6,0,3,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step217100 : Forces 13 101 12 [1,4,9,11,6,0,3,0,7,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217101 : Forces 13 101 12 [1,4,9,0,6,11,3,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217102 : Forces 13 101 12 [1,4,9,0,6,0,3,11,7,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step139799 : Forces 13 101 11 [1,4,9,0,6,0,3,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step217099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217100⟩, True.intro⟩, step217101⟩, True.intro⟩, step217102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79412 : Forces 13 101 10 [1,4,9,0,6,0,3,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step139795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139796⟩, True.intro⟩, step139797⟩, True.intro⟩, step139798⟩, True.intro⟩, True.intro⟩, step139799⟩, True.intro⟩
  decide +kernel

theorem step79413 : Forces 13 101 10 [1,4,0,9,6,0,3,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step79414 : Forces 13 101 10 [1,4,0,0,6,9,3,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79415 : Forces 13 101 10 [1,4,0,0,6,0,3,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step139800 : Forces 13 101 11 [1,4,0,0,6,0,3,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step139801 : Forces 13 101 11 [1,4,10,0,6,0,3,0,7,8,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step310089 : Forces 13 101 13 [1,4,0,10,6,0,3,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310090 : Forces 13 101 13 [1,4,12,10,6,0,3,0,7,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310091 : Forces 13 101 13 [1,4,0,10,6,12,3,0,7,8,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step310092 : Forces 13 101 13 [1,4,0,10,6,0,3,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step217103 : Forces 13 101 12 [1,4,0,10,6,0,3,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step310089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310090⟩, True.intro⟩, True.intro⟩, step310091⟩, True.intro⟩, step310092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139802 : Forces 13 101 11 [1,4,0,10,6,0,3,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step217103
  decide +kernel

theorem step139803 : Forces 13 101 11 [1,4,0,0,6,10,3,0,7,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step139804 : Forces 13 101 11 [1,4,0,0,6,0,3,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step79416 : Forces 13 101 10 [1,4,0,0,6,0,3,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step139800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139801⟩, step139802⟩, True.intro⟩, step139803⟩, True.intro⟩, step139804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37759 : Forces 13 101 9 [1,4,0,0,6,0,3,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step79411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79412⟩, step79413⟩, True.intro⟩, step79414⟩, True.intro⟩, step79415⟩, True.intro⟩, True.intro⟩, step79416⟩, True.intro⟩
  decide +kernel

theorem step79417 : Forces 13 101 10 [1,4,0,0,6,0,3,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217104 : Forces 13 101 12 [1,4,9,0,6,0,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step217105 : Forces 13 101 12 [1,4,9,11,6,0,3,0,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step217106 : Forces 13 101 12 [1,4,9,0,6,11,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217107 : Forces 13 101 12 [1,4,9,0,6,0,3,11,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step310093 : Forces 13 101 13 [1,4,9,0,6,0,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310094 : Forces 13 101 13 [1,4,9,12,6,0,3,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310095 : Forces 13 101 13 [1,4,9,0,6,12,3,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310096 : Forces 13 101 13 [1,4,9,0,6,0,3,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step217108 : Forces 13 101 12 [1,4,9,0,6,0,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step310093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310094⟩, True.intro⟩, step310095⟩, True.intro⟩, step310096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139805 : Forces 13 101 11 [1,4,9,0,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step217104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217105⟩, True.intro⟩, step217106⟩, True.intro⟩, step217107⟩, True.intro⟩, step217108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79418 : Forces 13 101 10 [1,4,9,0,6,0,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139805
  decide +kernel

theorem step217109 : Forces 13 101 12 [1,4,0,9,6,0,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217110 : Forces 13 101 12 [1,4,11,9,6,0,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step310097 : Forces 13 101 13 [1,4,0,9,6,11,3,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310098 : Forces 13 101 13 [1,4,12,9,6,11,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310099 : Forces 13 101 13 [1,4,0,9,6,11,3,12,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step310100 : Forces 13 101 13 [1,4,0,9,6,11,3,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step217111 : Forces 13 101 12 [1,4,0,9,6,11,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step310097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310099⟩, True.intro⟩, step310100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217112 : Forces 13 101 12 [1,4,0,9,6,0,3,11,7,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310101 : Forces 13 101 13 [1,4,0,9,6,0,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310102 : Forces 13 101 13 [1,4,12,9,6,0,3,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310103 : Forces 13 101 13 [1,4,0,9,6,12,3,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310104 : Forces 13 101 13 [1,4,0,9,6,0,3,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step217113 : Forces 13 101 12 [1,4,0,9,6,0,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step310101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310102⟩, True.intro⟩, True.intro⟩, step310103⟩, True.intro⟩, step310104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139806 : Forces 13 101 11 [1,4,0,9,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step217109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217110⟩, True.intro⟩, True.intro⟩, step217111⟩, True.intro⟩, step217112⟩, True.intro⟩, step217113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79419 : Forces 13 101 10 [1,4,0,9,6,0,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139806
  decide +kernel

theorem step217114 : Forces 13 101 12 [1,4,0,0,6,9,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step217115 : Forces 13 101 12 [1,4,11,0,6,9,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step381701 : Forces 13 101 14 [1,4,0,11,6,9,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381702 : Forces 13 101 14 [1,4,13,11,6,9,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step381703 : Forces 13 101 14 [1,4,0,11,6,9,3,13,7,0,8,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step420871 : Forces 13 101 15 [1,4,0,11,6,9,3,0,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420872 : Forces 13 101 15 [1,4,14,11,6,9,3,0,7,13,8,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step420873 : Forces 13 101 15 [1,4,0,11,6,9,3,14,7,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step381704 : Forces 13 101 14 [1,4,0,11,6,9,3,0,7,13,8,2] [] Required := by
  refine splitGap ?_ step420871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310105 : Forces 13 101 13 [1,4,0,11,6,9,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381703⟩, True.intro⟩, step381704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217116 : Forces 13 101 12 [1,4,0,11,6,9,3,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step310105
  decide +kernel

theorem step217117 : Forces 13 101 12 [1,4,0,0,6,9,3,11,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step217118 : Forces 13 101 12 [1,4,0,0,6,9,3,0,7,11,8,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step139807 : Forces 13 101 11 [1,4,0,0,6,9,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step217114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217115⟩, step217116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217117⟩, True.intro⟩, step217118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79420 : Forces 13 101 10 [1,4,0,0,6,9,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139807
  decide +kernel

theorem step217119 : Forces 13 101 12 [1,4,0,0,6,0,3,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step217120 : Forces 13 101 12 [1,4,11,0,6,0,3,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step217121 : Forces 13 101 12 [1,4,0,11,6,0,3,9,7,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step217122 : Forces 13 101 12 [1,4,0,0,6,11,3,9,7,0,8,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520628e294614a2912c518828c2),(238,p 0x3262922d4814a38f2c518828c2),(1191,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step217123 : Forces 13 101 12 [1,4,0,0,6,0,3,9,7,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step139808 : Forces 13 101 11 [1,4,0,0,6,0,3,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step217119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217120⟩, step217121⟩, True.intro⟩, step217122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79421 : Forces 13 101 10 [1,4,0,0,6,0,3,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139808
  decide +kernel

theorem step217124 : Forces 13 101 12 [1,4,0,0,6,0,3,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217125 : Forces 13 101 12 [1,4,11,0,6,0,3,0,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step217126 : Forces 13 101 12 [1,4,0,11,6,0,3,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step217127 : Forces 13 101 12 [1,4,0,0,6,11,3,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217128 : Forces 13 101 12 [1,4,0,0,6,0,3,11,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step139809 : Forces 13 101 11 [1,4,0,0,6,0,3,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step217124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217125⟩, step217126⟩, True.intro⟩, step217127⟩, True.intro⟩, step217128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79422 : Forces 13 101 10 [1,4,0,0,6,0,3,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step139809
  decide +kernel

theorem step37760 : Forces 13 101 9 [1,4,0,0,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step79417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79418⟩, step79419⟩, True.intro⟩, step79420⟩, True.intro⟩, step79421⟩, True.intro⟩, step79422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16927 : Forces 13 101 8 [1,4,0,0,6,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step37754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37755⟩, step37756⟩, True.intro⟩, step37757⟩, True.intro⟩, step37758⟩, True.intro⟩, step37759⟩, step37760⟩, True.intro⟩
  decide +kernel

theorem step37761 : Forces 13 101 9 [1,4,0,0,6,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79423 : Forces 13 101 10 [1,4,8,0,6,0,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79424 : Forces 13 101 10 [1,4,8,9,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79425 : Forces 13 101 10 [1,4,8,0,6,9,3,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step79426 : Forces 13 101 10 [1,4,8,0,6,0,3,9,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step139810 : Forces 13 101 11 [1,4,8,0,6,0,3,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139811 : Forces 13 101 11 [1,4,8,10,6,0,3,0,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step139812 : Forces 13 101 11 [1,4,8,0,6,10,3,0,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step139813 : Forces 13 101 11 [1,4,8,0,6,0,3,10,9,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step139814 : Forces 13 101 11 [1,4,8,0,6,0,3,0,9,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step79427 : Forces 13 101 10 [1,4,8,0,6,0,3,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step139810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139811⟩, True.intro⟩, step139812⟩, True.intro⟩, step139813⟩, True.intro⟩, True.intro⟩, step139814⟩, True.intro⟩
  decide +kernel

theorem step139815 : Forces 13 101 11 [1,4,8,0,6,0,3,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step139816 : Forces 13 101 11 [1,4,8,10,6,0,3,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step139817 : Forces 13 101 11 [1,4,8,0,6,10,3,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step139818 : Forces 13 101 11 [1,4,8,0,6,0,3,10,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step139819 : Forces 13 101 11 [1,4,8,0,6,0,3,0,10,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x89083873182108)] ?_
  decide +kernel

theorem step79428 : Forces 13 101 10 [1,4,8,0,6,0,3,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step139815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139816⟩, True.intro⟩, step139817⟩, True.intro⟩, step139818⟩, step139819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37762 : Forces 13 101 9 [1,4,8,0,6,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79424⟩, True.intro⟩, step79425⟩, True.intro⟩, step79426⟩, step79427⟩, True.intro⟩, step79428⟩, True.intro⟩
  decide +kernel

theorem step79429 : Forces 13 101 10 [1,4,0,8,6,0,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79430 : Forces 13 101 10 [1,4,9,8,6,0,3,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step79431 : Forces 13 101 10 [1,4,0,8,6,9,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(1250,p 0x19316a32a928388418420a2c418820c2),(208,p 0x64c5a8aa2420e24318818c2),(417,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step79432 : Forces 13 101 10 [1,4,0,8,6,0,3,9,0,7,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step139820 : Forces 13 101 11 [1,4,0,8,6,0,3,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139821 : Forces 13 101 11 [1,4,10,8,6,0,3,0,9,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step139822 : Forces 13 101 11 [1,4,0,8,6,10,3,0,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step139823 : Forces 13 101 11 [1,4,0,8,6,0,3,10,9,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step217129 : Forces 13 101 12 [1,4,0,8,6,0,3,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217130 : Forces 13 101 12 [1,4,11,8,6,0,3,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step217131 : Forces 13 101 12 [1,4,0,8,6,11,3,0,9,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217132 : Forces 13 101 12 [1,4,0,8,6,0,3,11,9,7,10,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step139824 : Forces 13 101 11 [1,4,0,8,6,0,3,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step217129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217130⟩, True.intro⟩, True.intro⟩, step217131⟩, True.intro⟩, step217132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79433 : Forces 13 101 10 [1,4,0,8,6,0,3,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step139820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139821⟩, True.intro⟩, True.intro⟩, step139822⟩, True.intro⟩, step139823⟩, True.intro⟩, True.intro⟩, step139824⟩, True.intro⟩
  decide +kernel

theorem step139825 : Forces 13 101 11 [1,4,0,8,6,0,3,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139826 : Forces 13 101 11 [1,4,10,8,6,0,3,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step139827 : Forces 13 101 11 [1,4,0,8,6,10,3,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step310106 : Forces 13 101 13 [1,4,0,8,6,0,3,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310107 : Forces 13 101 13 [1,4,12,8,6,0,3,10,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step310108 : Forces 13 101 13 [1,4,0,8,6,12,3,10,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step310109 : Forces 13 101 13 [1,4,0,8,6,0,3,10,12,7,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217133 : Forces 13 101 12 [1,4,0,8,6,0,3,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step310106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310107⟩, True.intro⟩, True.intro⟩, step310108⟩, True.intro⟩, True.intro⟩, step310109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139828 : Forces 13 101 11 [1,4,0,8,6,0,3,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step217133
  decide +kernel

theorem step310110 : Forces 13 101 13 [1,4,0,8,6,0,3,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310111 : Forces 13 101 13 [1,4,12,8,6,0,3,0,10,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step310112 : Forces 13 101 13 [1,4,0,8,6,12,3,0,10,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step310113 : Forces 13 101 13 [1,4,0,8,6,0,3,12,10,7,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217134 : Forces 13 101 12 [1,4,0,8,6,0,3,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step310110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310111⟩, True.intro⟩, True.intro⟩, step310112⟩, True.intro⟩, step310113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139829 : Forces 13 101 11 [1,4,0,8,6,0,3,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step217134
  decide +kernel

theorem step79434 : Forces 13 101 10 [1,4,0,8,6,0,3,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step139825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139826⟩, True.intro⟩, True.intro⟩, step139827⟩, True.intro⟩, step139828⟩, step139829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37763 : Forces 13 101 9 [1,4,0,8,6,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79430⟩, True.intro⟩, True.intro⟩, step79431⟩, True.intro⟩, step79432⟩, step79433⟩, True.intro⟩, step79434⟩, True.intro⟩
  decide +kernel

theorem step37764 : Forces 13 101 9 [1,4,0,0,6,8,3,0,0,7,0,2] [] Required := by
  refine priced 9998 [(304,p 0x64c5a8cb2620e29061482933c718838c2),(87,p 0x64c5a8cb2620e29061482913c618830c2),(174,p 0x19316a32990838f1c318818c2),(1261,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step79435 : Forces 13 101 10 [1,4,0,0,6,0,3,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step139830 : Forces 13 101 11 [1,4,9,0,6,0,3,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step139831 : Forces 13 101 11 [1,4,9,10,6,0,3,8,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step139832 : Forces 13 101 11 [1,4,9,0,6,10,3,8,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step139833 : Forces 13 101 11 [1,4,9,0,6,0,3,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step439597 : Forces 13 101 16 [1,4,9,0,6,0,3,8,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447315 : Forces 13 101 17 [1,4,9,15,6,0,3,8,0,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447316 : Forces 13 101 17 [1,4,9,15,6,16,3,8,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step447317 : Forces 13 101 17 [1,4,9,15,6,0,3,8,16,7,10,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step439598 : Forces 13 101 16 [1,4,9,15,6,0,3,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step447315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447316⟩, True.intro⟩, True.intro⟩, step447317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439599 : Forces 13 101 16 [1,4,9,0,6,15,3,8,0,7,10,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step447318 : Forces 13 101 17 [1,4,9,0,6,0,3,8,15,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447319 : Forces 13 101 17 [1,4,9,16,6,0,3,8,15,7,10,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step447320 : Forces 13 101 17 [1,4,9,0,6,16,3,8,15,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439600 : Forces 13 101 16 [1,4,9,0,6,0,3,8,15,7,10,2] [] Required := by
  refine splitGap ?_ step447318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447319⟩, True.intro⟩, step447320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420874 : Forces 13 101 15 [1,4,9,0,6,0,3,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step439597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439598⟩, True.intro⟩, step439599⟩, True.intro⟩, True.intro⟩, step439600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381705 : Forces 13 101 14 [1,4,9,0,6,0,3,8,0,7,10,2] [] Required := by
  refine advance 0 3 ?_ step420874
  decide +kernel

theorem step310114 : Forces 13 101 13 [1,4,9,0,6,0,3,8,0,7,10,2] [] Required := by
  refine advance 1 3 ?_ step381705
  decide +kernel

theorem step217135 : Forces 13 101 12 [1,4,9,0,6,0,3,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step310114
  decide +kernel

theorem step139834 : Forces 13 101 11 [1,4,9,0,6,0,3,8,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step217135
  decide +kernel

theorem step79436 : Forces 13 101 10 [1,4,9,0,6,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step139830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139831⟩, True.intro⟩, step139832⟩, True.intro⟩, True.intro⟩, step139833⟩, True.intro⟩, step139834⟩, True.intro⟩
  decide +kernel

theorem step139835 : Forces 13 101 11 [1,4,0,9,6,0,3,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139836 : Forces 13 101 11 [1,4,10,9,6,0,3,8,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step139837 : Forces 13 101 11 [1,4,0,9,6,10,3,8,0,7,0,2] [] Required := by
  refine priced 34 [(1,p 0xc98b519312818938c4984a4a44718838c2),(1,p 0x64c5a8c94940a49c4a4c24418820c2),(2,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step139838 : Forces 13 101 11 [1,4,0,9,6,0,3,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step381706 : Forces 13 101 14 [1,4,0,9,6,0,3,8,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381707 : Forces 13 101 14 [1,4,13,9,6,0,3,8,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381708 : Forces 13 101 14 [1,4,0,9,6,13,3,8,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step381709 : Forces 13 101 14 [1,4,0,9,6,0,3,8,13,7,10,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step310115 : Forces 13 101 13 [1,4,0,9,6,0,3,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step381706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381707⟩, True.intro⟩, True.intro⟩, step381708⟩, True.intro⟩, True.intro⟩, step381709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217136 : Forces 13 101 12 [1,4,0,9,6,0,3,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step310115
  decide +kernel

theorem step139839 : Forces 13 101 11 [1,4,0,9,6,0,3,8,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step217136
  decide +kernel

theorem step79437 : Forces 13 101 10 [1,4,0,9,6,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step139835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139836⟩, True.intro⟩, True.intro⟩, step139837⟩, True.intro⟩, True.intro⟩, step139838⟩, True.intro⟩, step139839⟩, True.intro⟩
  decide +kernel

theorem step79438 : Forces 13 101 10 [1,4,0,0,6,9,3,8,0,7,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step79439 : Forces 13 101 10 [1,4,0,0,6,0,3,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step79440 : Forces 13 101 10 [1,4,0,0,6,0,3,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37765 : Forces 13 101 9 [1,4,0,0,6,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step79435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79436⟩, step79437⟩, True.intro⟩, step79438⟩, True.intro⟩, True.intro⟩, step79439⟩, True.intro⟩, step79440⟩, True.intro⟩
  decide +kernel

theorem step79441 : Forces 13 101 10 [1,4,0,0,6,0,3,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step139840 : Forces 13 101 11 [1,4,9,0,6,0,3,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139841 : Forces 13 101 11 [1,4,9,10,6,0,3,0,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step139842 : Forces 13 101 11 [1,4,9,0,6,10,3,0,8,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step139843 : Forces 13 101 11 [1,4,9,0,6,0,3,10,8,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step217137 : Forces 13 101 12 [1,4,9,0,6,0,3,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step217138 : Forces 13 101 12 [1,4,9,11,6,0,3,0,8,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step217139 : Forces 13 101 12 [1,4,9,0,6,11,3,0,8,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217140 : Forces 13 101 12 [1,4,9,0,6,0,3,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step139844 : Forces 13 101 11 [1,4,9,0,6,0,3,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step217137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217138⟩, True.intro⟩, step217139⟩, True.intro⟩, step217140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79442 : Forces 13 101 10 [1,4,9,0,6,0,3,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step139840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139841⟩, True.intro⟩, step139842⟩, True.intro⟩, step139843⟩, True.intro⟩, True.intro⟩, step139844⟩, True.intro⟩
  decide +kernel

theorem step79443 : Forces 13 101 10 [1,4,0,9,6,0,3,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step79444 : Forces 13 101 10 [1,4,0,0,6,9,3,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79445 : Forces 13 101 10 [1,4,0,0,6,0,3,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step139845 : Forces 13 101 11 [1,4,0,0,6,0,3,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step139846 : Forces 13 101 11 [1,4,10,0,6,0,3,0,8,7,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step139847 : Forces 13 101 11 [1,4,0,10,6,0,3,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step139848 : Forces 13 101 11 [1,4,0,0,6,10,3,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step139849 : Forces 13 101 11 [1,4,0,0,6,0,3,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step79446 : Forces 13 101 10 [1,4,0,0,6,0,3,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step139845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139846⟩, step139847⟩, True.intro⟩, step139848⟩, True.intro⟩, step139849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37766 : Forces 13 101 9 [1,4,0,0,6,0,3,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step79441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79442⟩, step79443⟩, True.intro⟩, step79444⟩, True.intro⟩, step79445⟩, True.intro⟩, True.intro⟩, step79446⟩, True.intro⟩
  decide +kernel

theorem step79447 : Forces 13 101 10 [1,4,0,0,6,0,3,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217141 : Forces 13 101 12 [1,4,9,0,6,0,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step217142 : Forces 13 101 12 [1,4,9,11,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step217143 : Forces 13 101 12 [1,4,9,0,6,11,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217144 : Forces 13 101 12 [1,4,9,0,6,0,3,11,0,7,8,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step310116 : Forces 13 101 13 [1,4,9,0,6,0,3,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310117 : Forces 13 101 13 [1,4,9,12,6,0,3,0,11,7,8,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step310118 : Forces 13 101 13 [1,4,9,0,6,12,3,0,11,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310119 : Forces 13 101 13 [1,4,9,0,6,0,3,12,11,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217145 : Forces 13 101 12 [1,4,9,0,6,0,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step310116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310117⟩, True.intro⟩, step310118⟩, True.intro⟩, step310119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139850 : Forces 13 101 11 [1,4,9,0,6,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step217141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217142⟩, True.intro⟩, step217143⟩, True.intro⟩, step217144⟩, step217145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79448 : Forces 13 101 10 [1,4,9,0,6,0,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139850
  decide +kernel

theorem step79449 : Forces 13 101 10 [1,4,0,9,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step79450 : Forces 13 101 10 [1,4,0,0,6,9,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step217146 : Forces 13 101 12 [1,4,0,0,6,0,3,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217147 : Forces 13 101 12 [1,4,11,0,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step217148 : Forces 13 101 12 [1,4,0,11,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step217149 : Forces 13 101 12 [1,4,0,0,6,11,3,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217150 : Forces 13 101 12 [1,4,0,0,6,0,3,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step139851 : Forces 13 101 11 [1,4,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step217146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217147⟩, step217148⟩, True.intro⟩, step217149⟩, True.intro⟩, True.intro⟩, step217150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79451 : Forces 13 101 10 [1,4,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139851
  decide +kernel

theorem step217151 : Forces 13 101 12 [1,4,0,0,6,0,3,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217152 : Forces 13 101 12 [1,4,11,0,6,0,3,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step217153 : Forces 13 101 12 [1,4,0,11,6,0,3,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step217154 : Forces 13 101 12 [1,4,0,0,6,11,3,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217155 : Forces 13 101 12 [1,4,0,0,6,0,3,11,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step139852 : Forces 13 101 11 [1,4,0,0,6,0,3,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step217151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217152⟩, step217153⟩, True.intro⟩, step217154⟩, True.intro⟩, step217155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79452 : Forces 13 101 10 [1,4,0,0,6,0,3,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139852
  decide +kernel

theorem step37767 : Forces 13 101 9 [1,4,0,0,6,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step79447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79448⟩, step79449⟩, True.intro⟩, step79450⟩, True.intro⟩, step79451⟩, step79452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16928 : Forces 13 101 8 [1,4,0,0,6,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step37761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37762⟩, step37763⟩, True.intro⟩, step37764⟩, True.intro⟩, step37765⟩, step37766⟩, True.intro⟩, step37767⟩, True.intro⟩
  decide +kernel

theorem step37768 : Forces 13 101 9 [1,4,0,0,6,0,3,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
