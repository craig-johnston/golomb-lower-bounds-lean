import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19864 : Forces 13 101 8 [2,1,0,0,0,6,5,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step19865 : Forces 13 101 8 [2,1,7,0,0,6,5,0,0,0,0,4] [] Required := by
  refine priced 10003 [(67,p 0xcb2cb2520e29062678e41872083902),(600,p 0xcb2ca64a0e21061e68841842082102),(1066,p 0xcb2aa64a0e21061e58841842082102),(800,p 0x6554c8420314a)] ?_
  decide +kernel

theorem step19866 : Forces 13 101 8 [2,1,0,7,0,6,5,0,0,0,0,4] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step19867 : Forces 13 101 8 [2,1,0,0,7,6,5,0,0,0,0,4] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step19868 : Forces 13 101 8 [2,1,0,0,0,6,5,7,0,0,0,4] [] Required := by
  refine priced 10003 [(178,p 0xcb2c98940c49c5a4c4d13c718838c2),(889,p 0xcb2b94940949c4a4c44d24418820c2),(133,p 0x6595494a04a4e3cd24418820c2),(400,p 0xcb24a523491c318818c2),(444,p 0x5ca5282108)] ?_
  decide +kernel

theorem step44766 : Forces 13 101 9 [2,1,0,0,0,6,5,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step44767 : Forces 13 101 9 [2,1,8,0,0,6,5,0,7,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step44768 : Forces 13 101 9 [2,1,0,8,0,6,5,0,7,0,0,4] [] Required := by
  refine priced 9996 [(222,p 0x659314932620e2d062649483c718838c2),(222,p 0x65931492a4a0e25061e394824418820c2),(667,p 0x6593149264a0e21061e314824418820c2),(222,p 0x6592d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44769 : Forces 13 101 9 [2,1,0,0,8,6,5,0,7,0,0,4] [] Required := by
  refine priced 10002 [(222,p 0x659314932620e29061482913c718838c2),(445,p 0x65931492a4a0e250610828f2c518828c2),(222,p 0x1964b524990838b1c318818c2),(667,p 0x1964a524990838b1c318818c2)] ?_
  decide +kernel

theorem step44770 : Forces 13 101 9 [2,1,0,0,0,6,5,8,7,0,0,4] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step44771 : Forces 13 101 9 [2,1,0,0,0,6,5,0,7,8,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step92267 : Forces 13 101 10 [2,1,0,0,0,6,5,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step92268 : Forces 13 101 10 [2,1,9,0,0,6,5,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92269 : Forces 13 101 10 [2,1,0,9,0,6,5,0,7,0,8,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step155524 : Forces 13 101 11 [2,1,0,0,9,6,5,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155525 : Forces 13 101 11 [2,1,10,0,9,6,5,0,7,0,8,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step155526 : Forces 13 101 11 [2,1,0,10,9,6,5,0,7,0,8,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step155527 : Forces 13 101 11 [2,1,0,0,9,6,5,10,7,0,8,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step155528 : Forces 13 101 11 [2,1,0,0,9,6,5,0,7,10,8,4] [] Required := by
  refine priced 10000 [(667,p 0x15250712830f24418820c2),(666,p 0x13250710830d24418820c2),(667,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step92270 : Forces 13 101 10 [2,1,0,0,9,6,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step155524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155525⟩, step155526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155527⟩, True.intro⟩, step155528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92271 : Forces 13 101 10 [2,1,0,0,0,6,5,9,7,0,8,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92272 : Forces 13 101 10 [2,1,0,0,0,6,5,0,7,9,8,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44772 : Forces 13 101 9 [2,1,0,0,0,6,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step92267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92268⟩, step92269⟩, step92270⟩, True.intro⟩, True.intro⟩, step92271⟩, True.intro⟩, step92272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19869 : Forces 13 101 8 [2,1,0,0,0,6,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step44766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44767⟩, step44768⟩, step44769⟩, True.intro⟩, True.intro⟩, step44770⟩, True.intro⟩, step44771⟩, step44772⟩, True.intro⟩
  decide +kernel

theorem step44773 : Forces 13 101 9 [2,1,0,0,0,6,5,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44774 : Forces 13 101 9 [2,1,8,0,0,6,5,0,0,7,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step44775 : Forces 13 101 9 [2,1,0,8,0,6,5,0,0,7,0,4] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8caa4a0e250622394824418820c2),(555,p 0x64c5a8caa4a0e21061e394824418820c2),(556,p 0x64c5a8aa6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step44776 : Forces 13 101 9 [2,1,0,0,8,6,5,0,0,7,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step44777 : Forces 13 101 9 [2,1,0,0,0,6,5,8,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step44778 : Forces 13 101 9 [2,1,0,0,0,6,5,0,8,7,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step92273 : Forces 13 101 10 [2,1,0,0,0,6,5,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step92274 : Forces 13 101 10 [2,1,9,0,0,6,5,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155529 : Forces 13 101 11 [2,1,0,9,0,6,5,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155530 : Forces 13 101 11 [2,1,10,9,0,6,5,0,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step155531 : Forces 13 101 11 [2,1,0,9,10,6,5,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155532 : Forces 13 101 11 [2,1,0,9,0,6,5,10,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155533 : Forces 13 101 11 [2,1,0,9,0,6,5,0,10,7,8,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92275 : Forces 13 101 10 [2,1,0,9,0,6,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step155529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155530⟩, True.intro⟩, step155531⟩, True.intro⟩, True.intro⟩, step155532⟩, step155533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92276 : Forces 13 101 10 [2,1,0,0,9,6,5,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step92277 : Forces 13 101 10 [2,1,0,0,0,6,5,9,0,7,8,4] [] Required := by
  refine priced 9999 [(833,p 0xc94940a49c4a4c44f24418820c2),(417,p 0x2a4a503cb1c318818c2),(1250,p 0x4a523491c318818c2)] ?_
  decide +kernel

theorem step92278 : Forces 13 101 10 [2,1,0,0,0,6,5,0,9,7,8,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44779 : Forces 13 101 9 [2,1,0,0,0,6,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step92273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92274⟩, step92275⟩, step92276⟩, True.intro⟩, True.intro⟩, step92277⟩, step92278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19870 : Forces 13 101 8 [2,1,0,0,0,6,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44774⟩, step44775⟩, step44776⟩, True.intro⟩, True.intro⟩, step44777⟩, step44778⟩, True.intro⟩, step44779⟩, True.intro⟩
  decide +kernel

theorem step19871 : Forces 13 101 8 [2,1,0,0,0,6,5,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step9006 : Forces 13 101 7 [2,1,0,0,0,6,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19865⟩, step19866⟩, step19867⟩, True.intro⟩, True.intro⟩, step19868⟩, step19869⟩, step19870⟩, step19871⟩, True.intro⟩
  decide +kernel

theorem step19872 : Forces 13 101 8 [2,1,0,0,0,0,5,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step19873 : Forces 13 101 8 [2,1,7,0,0,0,5,6,0,0,0,4] [] Required := by
  refine priced 10000 [(156,p 0xcb2c96940a49c9a268a41852082902),(469,p 0xcb2b94940949c8a258a41852082902),(156,p 0xcb2b94940949c89a58a41852082902),(157,p 0xcb2b94940949c89a58a41852082102),(468,p 0xcb2a94940949c89a58841842082102),(156,p 0x195494a47962108),(1251,p 0x65525291e294a),(156,p 0x64a528294a)] ?_
  decide +kernel

theorem step44780 : Forces 13 101 9 [2,1,0,7,0,0,5,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step44781 : Forces 13 101 9 [2,1,8,7,0,0,5,6,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step44782 : Forces 13 101 9 [2,1,0,7,8,0,5,6,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44783 : Forces 13 101 9 [2,1,0,7,0,8,5,6,0,0,0,4] [] Required := by
  refine priced 10002 [(357,p 0x65964c4a0624e29262241482c518828c2),(119,p 0x65964b4a0524e25262241482c518828c2),(953,p 0x32caa4a5025271e314824418820c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step44784 : Forces 13 101 9 [2,1,0,7,0,0,5,6,8,0,0,4] [] Required := by
  refine priced 9997 [(91,p 0x659314918a40c51caa239482c518828c2),(757,p 0x659314916a40a51c9a239482c518828c2),(31,p 0x32c96a48a52099e294824418820c2),(333,p 0x32c94a48a52099e294824418820c2),(30,p 0x32c94a48a520896294824418820c2)] ?_
  decide +kernel

theorem step44785 : Forces 13 101 9 [2,1,0,7,0,0,5,6,0,8,0,4] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8c98940a49c9a241482c518828c2),(513,p 0x3262d45494a089a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step92279 : Forces 13 101 10 [2,1,0,7,0,0,5,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92280 : Forces 13 101 10 [2,1,9,7,0,0,5,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92281 : Forces 13 101 10 [2,1,0,7,9,0,5,6,0,0,8,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step92282 : Forces 13 101 10 [2,1,0,7,0,9,5,6,0,0,8,4] [] Required := by
  refine priced 10002 [(476,p 0x1964b4a0524e25262241482c518828c2),(714,p 0xcae525025271e314824418820c2),(239,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step92283 : Forces 13 101 10 [2,1,0,7,0,0,5,6,9,0,8,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step155534 : Forces 13 101 11 [2,1,0,7,0,0,5,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155535 : Forces 13 101 11 [2,1,10,7,0,0,5,6,0,9,8,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step155536 : Forces 13 101 11 [2,1,0,7,10,0,5,6,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155537 : Forces 13 101 11 [2,1,0,7,0,10,5,6,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155538 : Forces 13 101 11 [2,1,0,7,0,0,5,6,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92284 : Forces 13 101 10 [2,1,0,7,0,0,5,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step155534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155535⟩, True.intro⟩, step155536⟩, step155537⟩, True.intro⟩, True.intro⟩, step155538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44786 : Forces 13 101 9 [2,1,0,7,0,0,5,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step92279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92280⟩, True.intro⟩, step92281⟩, step92282⟩, True.intro⟩, True.intro⟩, step92283⟩, step92284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19874 : Forces 13 101 8 [2,1,0,7,0,0,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44781⟩, True.intro⟩, step44782⟩, step44783⟩, True.intro⟩, True.intro⟩, step44784⟩, step44785⟩, step44786⟩, True.intro⟩
  decide +kernel

theorem step44787 : Forces 13 101 9 [2,1,0,0,7,0,5,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step44788 : Forces 13 101 9 [2,1,8,0,7,0,5,6,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step44789 : Forces 13 101 9 [2,1,0,8,7,0,5,6,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44790 : Forces 13 101 9 [2,1,0,0,7,8,5,6,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44791 : Forces 13 101 9 [2,1,0,0,7,0,5,6,8,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step92285 : Forces 13 101 10 [2,1,0,0,7,0,5,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92286 : Forces 13 101 10 [2,1,9,0,7,0,5,6,0,8,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92287 : Forces 13 101 10 [2,1,0,9,7,0,5,6,0,8,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92288 : Forces 13 101 10 [2,1,0,0,7,9,5,6,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92289 : Forces 13 101 10 [2,1,0,0,7,0,5,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155539 : Forces 13 101 11 [2,1,0,0,7,0,5,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155540 : Forces 13 101 11 [2,1,10,0,7,0,5,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155541 : Forces 13 101 11 [2,1,0,10,7,0,5,6,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155542 : Forces 13 101 11 [2,1,0,0,7,10,5,6,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155543 : Forces 13 101 11 [2,1,0,0,7,0,5,6,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92290 : Forces 13 101 10 [2,1,0,0,7,0,5,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step155539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155540⟩, step155541⟩, True.intro⟩, step155542⟩, True.intro⟩, True.intro⟩, step155543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44792 : Forces 13 101 9 [2,1,0,0,7,0,5,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step92285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92286⟩, step92287⟩, True.intro⟩, step92288⟩, True.intro⟩, True.intro⟩, step92289⟩, True.intro⟩, step92290⟩, True.intro⟩
  decide +kernel

theorem step92291 : Forces 13 101 10 [2,1,0,0,7,0,5,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92292 : Forces 13 101 10 [2,1,9,0,7,0,5,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92293 : Forces 13 101 10 [2,1,0,9,7,0,5,6,0,0,8,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step92294 : Forces 13 101 10 [2,1,0,0,7,9,5,6,0,0,8,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92295 : Forces 13 101 10 [2,1,0,0,7,0,5,6,9,0,8,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40a51c992628f34618828c2),(3,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step155544 : Forces 13 101 11 [2,1,0,0,7,0,5,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155545 : Forces 13 101 11 [2,1,10,0,7,0,5,6,0,9,8,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step155546 : Forces 13 101 11 [2,1,0,10,7,0,5,6,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155547 : Forces 13 101 11 [2,1,0,0,7,10,5,6,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155548 : Forces 13 101 11 [2,1,0,0,7,0,5,6,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92296 : Forces 13 101 10 [2,1,0,0,7,0,5,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step155544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155545⟩, step155546⟩, True.intro⟩, step155547⟩, True.intro⟩, True.intro⟩, step155548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44793 : Forces 13 101 9 [2,1,0,0,7,0,5,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step92291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92292⟩, step92293⟩, True.intro⟩, step92294⟩, True.intro⟩, True.intro⟩, step92295⟩, step92296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19875 : Forces 13 101 8 [2,1,0,0,7,0,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44788⟩, step44789⟩, True.intro⟩, step44790⟩, True.intro⟩, True.intro⟩, step44791⟩, step44792⟩, step44793⟩, True.intro⟩
  decide +kernel

theorem step19876 : Forces 13 101 8 [2,1,0,0,0,7,5,6,0,0,0,4] [] Required := by
  refine priced 10003 [(178,p 0xcb2c98940c49c5a4c4d13c718838c2),(889,p 0xcb2b94940949c4a4c44d24418820c2),(133,p 0x6595494a04a4e3cd24418820c2),(400,p 0xcb24a523491c318818c2),(444,p 0x5ca5282108)] ?_
  decide +kernel

theorem step19877 : Forces 13 101 8 [2,1,0,0,0,0,5,6,7,0,0,4] [] Required := by
  refine priced 10000 [(180,p 0xcb26292314816a3954cf2c518828c2),(541,p 0x659314918a41344f2c518828c2),(180,p 0x659314918a41344d2c518828c2),(180,p 0x6592d4914a4133cb24418820c2),(90,p 0xc94a5112c91c318818c2),(180,p 0xc94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step44794 : Forces 13 101 9 [2,1,0,0,0,0,5,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step44795 : Forces 13 101 9 [2,1,8,0,0,0,5,6,0,7,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step92297 : Forces 13 101 10 [2,1,0,8,0,0,5,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92298 : Forces 13 101 10 [2,1,9,8,0,0,5,6,0,7,0,4] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0524e4d118a40c51852882942),(222,p 0x3262d464c4a04a4e4d118a40c51852882942),(126,p 0x3262d464b4a04a4e45118a40a51852882942),(159,p 0x3262d45ca4a04a4e45114a40a51852882942),(601,p 0xc98b513252822314a),(32,p 0xc98b51325281a294a),(31,p 0x62d625291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step92299 : Forces 13 101 10 [2,1,0,8,9,0,5,6,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0x3262d464b4a0524e4c831441882c518828c2)] ?_
  decide +kernel

theorem step92300 : Forces 13 101 10 [2,1,0,8,0,9,5,6,0,7,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92301 : Forces 13 101 10 [2,1,0,8,0,0,5,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step155549 : Forces 13 101 11 [2,1,0,8,0,0,5,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155550 : Forces 13 101 11 [2,1,10,8,0,0,5,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155551 : Forces 13 101 11 [2,1,0,8,10,0,5,6,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155552 : Forces 13 101 11 [2,1,0,8,0,10,5,6,0,7,9,4] [] Required := by
  refine priced 10002 [(159,p 0x64c4a05a4e29262241482c518828c2),(317,p 0x64b4a0524e25262241482c518828c2),(953,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step155553 : Forces 13 101 11 [2,1,0,8,0,0,5,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step92302 : Forces 13 101 10 [2,1,0,8,0,0,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step155549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155550⟩, True.intro⟩, step155551⟩, step155552⟩, True.intro⟩, True.intro⟩, step155553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44796 : Forces 13 101 9 [2,1,0,8,0,0,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step92297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92298⟩, True.intro⟩, step92299⟩, step92300⟩, True.intro⟩, True.intro⟩, step92301⟩, True.intro⟩, step92302⟩, True.intro⟩
  decide +kernel

theorem step92303 : Forces 13 101 10 [2,1,0,0,8,0,5,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92304 : Forces 13 101 10 [2,1,9,0,8,0,5,6,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92305 : Forces 13 101 10 [2,1,0,9,8,0,5,6,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0x3262d464b4a0524e4c831441882c518828c2)] ?_
  decide +kernel

theorem step92306 : Forces 13 101 10 [2,1,0,0,8,9,5,6,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92307 : Forces 13 101 10 [2,1,0,0,8,0,5,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155554 : Forces 13 101 11 [2,1,0,0,8,0,5,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155555 : Forces 13 101 11 [2,1,10,0,8,0,5,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155556 : Forces 13 101 11 [2,1,0,10,8,0,5,6,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155557 : Forces 13 101 11 [2,1,0,0,8,10,5,6,0,7,9,4] [] Required := by
  refine priced 10003 [(667,p 0x32625029271293112c518828c2),(1333,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step155558 : Forces 13 101 11 [2,1,0,0,8,0,5,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step92308 : Forces 13 101 10 [2,1,0,0,8,0,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step155554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155555⟩, step155556⟩, True.intro⟩, step155557⟩, True.intro⟩, True.intro⟩, step155558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44797 : Forces 13 101 9 [2,1,0,0,8,0,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step92303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92304⟩, step92305⟩, True.intro⟩, step92306⟩, True.intro⟩, True.intro⟩, step92307⟩, True.intro⟩, step92308⟩, True.intro⟩
  decide +kernel

theorem step44798 : Forces 13 101 9 [2,1,0,0,0,8,5,6,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step44799 : Forces 13 101 9 [2,1,0,0,0,0,5,6,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step92309 : Forces 13 101 10 [2,1,0,0,0,0,5,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step92310 : Forces 13 101 10 [2,1,9,0,0,0,5,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155559 : Forces 13 101 11 [2,1,0,9,0,0,5,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155560 : Forces 13 101 11 [2,1,10,9,0,0,5,6,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step155561 : Forces 13 101 11 [2,1,0,9,10,0,5,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155562 : Forces 13 101 11 [2,1,0,9,0,10,5,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155563 : Forces 13 101 11 [2,1,0,9,0,0,5,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step92311 : Forces 13 101 10 [2,1,0,9,0,0,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step155559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155560⟩, True.intro⟩, step155561⟩, step155562⟩, True.intro⟩, True.intro⟩, step155563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155564 : Forces 13 101 11 [2,1,0,0,9,0,5,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155565 : Forces 13 101 11 [2,1,10,0,9,0,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step155566 : Forces 13 101 11 [2,1,0,10,9,0,5,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155567 : Forces 13 101 11 [2,1,0,0,9,10,5,6,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155568 : Forces 13 101 11 [2,1,0,0,9,0,5,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92312 : Forces 13 101 10 [2,1,0,0,9,0,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step155564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155565⟩, step155566⟩, True.intro⟩, step155567⟩, True.intro⟩, True.intro⟩, step155568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155569 : Forces 13 101 11 [2,1,0,0,0,9,5,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step155570 : Forces 13 101 11 [2,1,10,0,0,9,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step395829 : Forces 13 101 14 [2,1,0,10,0,9,5,6,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395830 : Forces 13 101 14 [2,1,13,10,0,9,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step448913 : Forces 13 101 17 [2,1,0,10,13,9,5,6,0,7,8,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448914 : Forces 13 101 17 [2,1,16,10,13,9,5,6,0,7,8,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step448915 : Forces 13 101 17 [2,1,0,10,13,9,5,6,16,7,8,4] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step443222 : Forces 13 101 16 [2,1,0,10,13,9,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step448913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429012 : Forces 13 101 15 [2,1,0,10,13,9,5,6,0,7,8,4] [] Required := by
  refine advance 9 11 ?_ step443222
  decide +kernel

theorem step395831 : Forces 13 101 14 [2,1,0,10,13,9,5,6,0,7,8,4] [] Required := by
  refine advance 5 7 ?_ step429012
  decide +kernel

theorem step395832 : Forces 13 101 14 [2,1,0,10,0,9,5,6,13,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step332838 : Forces 13 101 13 [2,1,0,10,0,9,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step395829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395830⟩, True.intro⟩, step395831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237370 : Forces 13 101 12 [2,1,0,10,0,9,5,6,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step332838
  decide +kernel

theorem step155571 : Forces 13 101 11 [2,1,0,10,0,9,5,6,0,7,8,4] [] Required := by
  refine advance 6 8 ?_ step237370
  decide +kernel

theorem step155572 : Forces 13 101 11 [2,1,0,0,10,9,5,6,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155573 : Forces 13 101 11 [2,1,0,0,0,9,5,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step92313 : Forces 13 101 10 [2,1,0,0,0,9,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step155569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155570⟩, step155571⟩, step155572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92314 : Forces 13 101 10 [2,1,0,0,0,0,5,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44800 : Forces 13 101 9 [2,1,0,0,0,0,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step92309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92310⟩, step92311⟩, step92312⟩, step92313⟩, True.intro⟩, True.intro⟩, step92314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19878 : Forces 13 101 8 [2,1,0,0,0,0,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step44794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44795⟩, step44796⟩, step44797⟩, step44798⟩, True.intro⟩, True.intro⟩, step44799⟩, True.intro⟩, step44800⟩, True.intro⟩
  decide +kernel

theorem step19879 : Forces 13 101 8 [2,1,0,0,0,0,5,6,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step9007 : Forces 13 101 7 [2,1,0,0,0,0,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step19872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19873⟩, step19874⟩, step19875⟩, step19876⟩, True.intro⟩, True.intro⟩, step19877⟩, step19878⟩, step19879⟩, True.intro⟩
  decide +kernel

end Pure13L101
