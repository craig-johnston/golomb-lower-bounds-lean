import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12317 : Forces 13 101 8 [1,3,0,0,0,0,2,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12318 : Forces 13 101 8 [1,3,7,0,0,0,2,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step26941 : Forces 13 101 9 [1,3,0,7,0,0,2,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step26942 : Forces 13 101 9 [1,3,8,7,0,0,2,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26943 : Forces 13 101 9 [1,3,0,7,8,0,2,0,0,0,6,5] [] Required := by
  refine priced 33 [(1,p 0x32caa520e4c831439882c518828c2),(2,p 0x32caa520e44831439882c518828c2),(1,p 0x32caa520e448314398824418820c2)] ?_
  decide +kernel

theorem step26944 : Forces 13 101 9 [1,3,0,7,0,8,2,0,0,0,6,5] [] Required := by
  refine priced 10002 [(238,p 0x32cae520e250622394824418820c2),(238,p 0x32ca64a0e21061e394824418820c2),(953,p 0x32ba64a0e21061e394824418820c2),(238,p 0x32ba64a0e21061e314824418820c2),(238,p 0x2a9a2420e)] ?_
  decide +kernel

theorem step26945 : Forces 13 101 9 [1,3,0,7,0,0,2,8,0,0,6,5] [] Required := by
  refine priced 10001 [(667,p 0x32c96940b49c9a241482c518828c2),(666,p 0x32a92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step26946 : Forces 13 101 9 [1,3,0,7,0,0,2,0,8,0,6,5] [] Required := by
  refine priced 10000 [(333,p 0x3262925cb41c9a239482c518828c2),(334,p 0x32629254a41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step58526 : Forces 13 101 10 [1,3,0,7,0,0,2,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58527 : Forces 13 101 10 [1,3,9,7,0,0,2,0,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step58528 : Forces 13 101 10 [1,3,0,7,9,0,2,0,0,8,6,5] [] Required := by
  refine priced 16 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step58529 : Forces 13 101 10 [1,3,0,7,0,9,2,0,0,8,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58530 : Forces 13 101 10 [1,3,0,7,0,0,2,9,0,8,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58531 : Forces 13 101 10 [1,3,0,7,0,0,2,0,9,8,6,5] [] Required := by
  refine priced 10003 [(476,p 0x5cb41c89e39482c518828c2),(953,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step26947 : Forces 13 101 9 [1,3,0,7,0,0,2,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step58526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58527⟩, True.intro⟩, step58528⟩, step58529⟩, True.intro⟩, step58530⟩, step58531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12319 : Forces 13 101 8 [1,3,0,7,0,0,2,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step26941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26942⟩, True.intro⟩, step26943⟩, step26944⟩, True.intro⟩, step26945⟩, step26946⟩, step26947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26948 : Forces 13 101 9 [1,3,0,0,7,0,2,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step26949 : Forces 13 101 9 [1,3,8,0,7,0,2,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26950 : Forces 13 101 9 [1,3,0,8,7,0,2,0,0,0,6,5] [] Required := by
  refine priced 33 [(1,p 0x32caa520e4c831439882c518828c2),(2,p 0x32caa520e44831439882c518828c2),(1,p 0x32caa520e448314398824418820c2)] ?_
  decide +kernel

theorem step26951 : Forces 13 101 9 [1,3,0,0,7,8,2,0,0,0,6,5] [] Required := by
  refine priced 9995 [(481,p 0x32cb2620e29061282913c718838c2),(149,p 0x195d3250710830b1c318818c2),(740,p 0xcaa890838b1c318818c2),(37,p 0xaa689083891c318818c2)] ?_
  decide +kernel

theorem step58532 : Forces 13 101 10 [1,3,0,0,7,0,2,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step58533 : Forces 13 101 10 [1,3,9,0,7,0,2,8,0,0,6,5] [] Required := by
  refine priced 10000 [(909,p 0x195494a04a4e44731458a41852082902),(2727,p 0xa9294873182108),(3637,p 0x2a4a52)] ?_
  decide +kernel

theorem step58534 : Forces 13 101 10 [1,3,0,9,7,0,2,8,0,0,6,5] [] Required := by
  refine priced 9999 [(476,p 0x1964b4a05a4e4c831441882c518828c2),(159,p 0x1964a4a0524e44831441882c518828c2),(317,p 0x1964a4a0524e44831439882c518828c2),(159,p 0x195ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step58535 : Forces 13 101 10 [1,3,0,0,7,9,2,8,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58536 : Forces 13 101 10 [1,3,0,0,7,0,2,8,9,0,6,5] [] Required := by
  refine priced 10001 [(79,p 0x19314918a40c51c99262912c518828c2),(768,p 0x19314916a40b51c99262912c518828c2),(79,p 0x19314916a40b51c990628b2c518828c2),(26,p 0xb52888e628b1c318818c2),(529,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step266056 : Forces 13 101 13 [1,3,0,0,7,0,2,8,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266057 : Forces 13 101 13 [1,3,12,0,7,0,2,8,0,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step266058 : Forces 13 101 13 [1,3,0,12,7,0,2,8,0,9,6,5] [] Required := by
  refine priced 10000 [(430,p 0x64b4a05a4e4c831441882c518828c2),(645,p 0x64a4a0524e44831439882c518828c2),(108,p 0x252922398a1c318818c2)] ?_
  decide +kernel

theorem step266059 : Forces 13 101 13 [1,3,0,0,7,12,2,8,0,9,6,5] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step266060 : Forces 13 101 13 [1,3,0,0,7,0,2,8,12,9,6,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step178107 : Forces 13 101 12 [1,3,0,0,7,0,2,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step266056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266057⟩, step266058⟩, True.intro⟩, step266059⟩, True.intro⟩, True.intro⟩, step266060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110873 : Forces 13 101 11 [1,3,0,0,7,0,2,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step178107
  decide +kernel

theorem step58537 : Forces 13 101 10 [1,3,0,0,7,0,2,8,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step110873
  decide +kernel

theorem step26952 : Forces 13 101 9 [1,3,0,0,7,0,2,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step58532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58533⟩, step58534⟩, True.intro⟩, step58535⟩, True.intro⟩, True.intro⟩, step58536⟩, step58537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58538 : Forces 13 101 10 [1,3,0,0,7,0,2,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110874 : Forces 13 101 11 [1,3,9,0,7,0,2,0,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step110875 : Forces 13 101 11 [1,3,9,10,7,0,2,0,8,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step110876 : Forces 13 101 11 [1,3,9,0,7,10,2,0,8,0,6,5] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step110877 : Forces 13 101 11 [1,3,9,0,7,0,2,10,8,0,6,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step110878 : Forces 13 101 11 [1,3,9,0,7,0,2,0,8,10,6,5] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step58539 : Forces 13 101 10 [1,3,9,0,7,0,2,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step110874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110875⟩, True.intro⟩, step110876⟩, True.intro⟩, step110877⟩, True.intro⟩, step110878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58540 : Forces 13 101 10 [1,3,0,9,7,0,2,0,8,0,6,5] [] Required := by
  refine priced 9996 [(121,p 0x19314932620e64a31449883c718838c2),(303,p 0x1931492e5a0e4c831439882c518828c2),(606,p 0x1931492a520e44731439882c518828c2),(182,p 0xa528398c)] ?_
  decide +kernel

theorem step58541 : Forces 13 101 10 [1,3,0,0,7,9,2,0,8,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58542 : Forces 13 101 10 [1,3,0,0,7,0,2,9,8,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step110879 : Forces 13 101 11 [1,3,0,0,7,0,2,0,8,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110880 : Forces 13 101 11 [1,3,10,0,7,0,2,0,8,9,6,5] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step110881 : Forces 13 101 11 [1,3,0,10,7,0,2,0,8,9,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step110882 : Forces 13 101 11 [1,3,0,0,7,10,2,0,8,9,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step110883 : Forces 13 101 11 [1,3,0,0,7,0,2,10,8,9,6,5] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step58543 : Forces 13 101 10 [1,3,0,0,7,0,2,0,8,9,6,5] [] Required := by
  refine splitGap ?_ step110879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110880⟩, step110881⟩, True.intro⟩, step110882⟩, True.intro⟩, step110883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26953 : Forces 13 101 9 [1,3,0,0,7,0,2,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step58538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58539⟩, step58540⟩, True.intro⟩, step58541⟩, True.intro⟩, step58542⟩, True.intro⟩, step58543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58544 : Forces 13 101 10 [1,3,0,0,7,0,2,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58545 : Forces 13 101 10 [1,3,9,0,7,0,2,0,0,8,6,5] [] Required := by
  refine priced 10000 [(833,p 0xba64a0e3c731458a41842082102),(834,p 0xaa2420e1cc6162106),(1666,p 0x2a89083873182108),(834,p 0x2689083873182108)] ?_
  decide +kernel

theorem step58546 : Forces 13 101 10 [1,3,0,9,7,0,2,0,0,8,6,5] [] Required := by
  refine priced 16 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step58547 : Forces 13 101 10 [1,3,0,0,7,9,2,0,0,8,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58548 : Forces 13 101 10 [1,3,0,0,7,0,2,9,0,8,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58549 : Forces 13 101 10 [1,3,0,0,7,0,2,0,9,8,6,5] [] Required := by
  refine priced 10000 [(476,p 0x5cb41c990628f2c518828c2),(318,p 0x5ca41c890628f2c518828c2),(158,p 0x4c941c78e628b24418820c2),(635,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26954 : Forces 13 101 9 [1,3,0,0,7,0,2,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step58544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58545⟩, step58546⟩, True.intro⟩, step58547⟩, True.intro⟩, step58548⟩, step58549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12320 : Forces 13 101 8 [1,3,0,0,7,0,2,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step26948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26949⟩, step26950⟩, True.intro⟩, step26951⟩, True.intro⟩, step26952⟩, step26953⟩, step26954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26955 : Forces 13 101 9 [1,3,0,0,0,7,2,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step26956 : Forces 13 101 9 [1,3,8,0,0,7,2,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26957 : Forces 13 101 9 [1,3,0,8,0,7,2,0,0,0,6,5] [] Required := by
  refine priced 10002 [(238,p 0x32cae520e250622394824418820c2),(238,p 0x32ca64a0e21061e394824418820c2),(953,p 0x32ba64a0e21061e394824418820c2),(238,p 0x32ba64a0e21061e314824418820c2),(238,p 0x2a9a2420e)] ?_
  decide +kernel

theorem step26958 : Forces 13 101 9 [1,3,0,0,8,7,2,0,0,0,6,5] [] Required := by
  refine priced 9995 [(481,p 0x32cb2620e29061282913c718838c2),(149,p 0x195d3250710830b1c318818c2),(740,p 0xcaa890838b1c318818c2),(37,p 0xaa689083891c318818c2)] ?_
  decide +kernel

theorem step26959 : Forces 13 101 9 [1,3,0,0,0,7,2,8,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26960 : Forces 13 101 9 [1,3,0,0,0,7,2,0,8,0,6,5] [] Required := by
  refine priced 10000 [(698,p 0x3262924c941c4a0c44f24418820c2),(697,p 0x3262924c941c420c3cd24418820c2),(233,p 0x325a924c941c420c3cb24318818c2),(116,p 0x17294922420e3c91c318818c2),(116,p 0x294a22420e3c91c318818c2)] ?_
  decide +kernel

theorem step26961 : Forces 13 101 9 [1,3,0,0,0,7,2,0,0,8,6,5] [] Required := by
  refine priced 10002 [(244,p 0x1954a41c4a0c44f24418820c2),(732,p 0x1954941c420c3cf24418820c2),(244,p 0x174c941c420c3cb24418820c2),(487,p 0x1544841c420c3cb24318818c2),(244,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step12321 : Forces 13 101 8 [1,3,0,0,0,7,2,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step26955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26956⟩, step26957⟩, step26958⟩, True.intro⟩, True.intro⟩, step26959⟩, step26960⟩, step26961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26962 : Forces 13 101 9 [1,3,0,0,0,0,2,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step26963 : Forces 13 101 9 [1,3,8,0,0,0,2,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26964 : Forces 13 101 9 [1,3,0,8,0,0,2,7,0,0,6,5] [] Required := by
  refine priced 10001 [(667,p 0x32c96940b49c9a241482c518828c2),(666,p 0x32a92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step110884 : Forces 13 101 11 [1,3,0,0,8,0,2,7,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step110885 : Forces 13 101 11 [1,3,10,0,8,0,2,7,0,0,6,5] [] Required := by
  refine priced 5 [(1,p 0x195494a04a4e44731458841842082102),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step110886 : Forces 13 101 11 [1,3,0,10,8,0,2,7,0,0,6,5] [] Required := by
  refine priced 9997 [(357,p 0x1964b4a05a4e4c831441882c518828c2),(357,p 0x1964a4a0524e4c831441882c518828c2),(357,p 0x1964a4a0524e44831439882c518828c2),(358,p 0xa52818c6)] ?_
  decide +kernel

theorem step110887 : Forces 13 101 11 [1,3,0,0,8,10,2,7,0,0,6,5] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step110888 : Forces 13 101 11 [1,3,0,0,8,0,2,7,10,0,6,5] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step266061 : Forces 13 101 13 [1,3,0,0,8,0,2,7,0,10,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266062 : Forces 13 101 13 [1,3,12,0,8,0,2,7,0,10,6,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step355810 : Forces 13 101 14 [1,3,0,12,8,0,2,7,0,10,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step355811 : Forces 13 101 14 [1,3,13,12,8,0,2,7,0,10,6,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step355812 : Forces 13 101 14 [1,3,0,12,8,13,2,7,0,10,6,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step355813 : Forces 13 101 14 [1,3,0,12,8,0,2,7,13,10,6,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step266063 : Forces 13 101 13 [1,3,0,12,8,0,2,7,0,10,6,5] [] Required := by
  refine splitGap ?_ step355810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355811⟩, True.intro⟩, True.intro⟩, step355812⟩, True.intro⟩, True.intro⟩, step355813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266064 : Forces 13 101 13 [1,3,0,0,8,12,2,7,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step266065 : Forces 13 101 13 [1,3,0,0,8,0,2,7,12,10,6,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178108 : Forces 13 101 12 [1,3,0,0,8,0,2,7,0,10,6,5] [] Required := by
  refine splitGap ?_ step266061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266062⟩, step266063⟩, True.intro⟩, step266064⟩, True.intro⟩, True.intro⟩, step266065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110889 : Forces 13 101 11 [1,3,0,0,8,0,2,7,0,10,6,5] [] Required := by
  refine advance 10 12 ?_ step178108
  decide +kernel

theorem step58550 : Forces 13 101 10 [1,3,0,0,8,0,2,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step110884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110885⟩, step110886⟩, True.intro⟩, step110887⟩, True.intro⟩, True.intro⟩, step110888⟩, step110889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26965 : Forces 13 101 9 [1,3,0,0,8,0,2,7,0,0,6,5] [] Required := by
  refine advance 6 8 ?_ step58550
  decide +kernel

theorem step26966 : Forces 13 101 9 [1,3,0,0,0,8,2,7,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26967 : Forces 13 101 9 [1,3,0,0,0,0,2,7,8,0,6,5] [] Required := by
  refine priced 10000 [(672,p 0x326292314818a3954d134518828c2),(168,p 0xc94a4933cb24418820c2),(84,p 0x14a5112c924318818c2),(421,p 0x52942c924318818c2),(84,p 0x52942c91c318818c2)] ?_
  decide +kernel

theorem step26968 : Forces 13 101 9 [1,3,0,0,0,0,2,7,0,8,6,5] [] Required := by
  refine priced 9999 [(833,p 0x192d2816939344f2c518828c2),(417,p 0x12948f2cb1c318818c2),(417,p 0x12948f2c91c318818c2),(416,p 0x7962108)] ?_
  decide +kernel

theorem step12322 : Forces 13 101 8 [1,3,0,0,0,0,2,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step26962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26963⟩, step26964⟩, step26965⟩, step26966⟩, True.intro⟩, True.intro⟩, step26967⟩, step26968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26969 : Forces 13 101 9 [1,3,0,0,0,0,2,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step26970 : Forces 13 101 9 [1,3,8,0,0,0,2,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26971 : Forces 13 101 9 [1,3,0,8,0,0,2,0,7,0,6,5] [] Required := by
  refine priced 10000 [(333,p 0x3262925cb41c9a239482c518828c2),(334,p 0x32629254a41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step58551 : Forces 13 101 10 [1,3,0,0,8,0,2,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58552 : Forces 13 101 10 [1,3,9,0,8,0,2,0,7,0,6,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step58553 : Forces 13 101 10 [1,3,0,9,8,0,2,0,7,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step58554 : Forces 13 101 10 [1,3,0,0,8,9,2,0,7,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58555 : Forces 13 101 10 [1,3,0,0,8,0,2,9,7,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58556 : Forces 13 101 10 [1,3,0,0,8,0,2,0,7,9,6,5] [] Required := by
  refine priced 25 [(1,p 0x5cb41c990628f2c518828c2),(2,p 0x4c941c88e628d24418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step26972 : Forces 13 101 9 [1,3,0,0,8,0,2,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step58551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58552⟩, step58553⟩, True.intro⟩, step58554⟩, True.intro⟩, step58555⟩, True.intro⟩, step58556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58557 : Forces 13 101 10 [1,3,0,0,0,8,2,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step58558 : Forces 13 101 10 [1,3,9,0,0,8,2,0,7,0,6,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step58559 : Forces 13 101 10 [1,3,0,9,0,8,2,0,7,0,6,5] [] Required := by
  refine priced 9998 [(119,p 0x19314932620e31062a494844718838c2),(39,p 0x19314932620e31062649483c718838c2),(40,p 0x19314932620e2d062649483c718838c2),(39,p 0x19314932620e2d062649483c618830c2),(1067,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step266066 : Forces 13 101 13 [1,3,0,0,9,8,2,0,7,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step355814 : Forces 13 101 14 [1,3,12,0,9,8,2,0,7,0,6,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step355815 : Forces 13 101 14 [1,3,12,13,9,8,2,0,7,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step355816 : Forces 13 101 14 [1,3,12,0,9,8,2,13,7,0,6,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step355817 : Forces 13 101 14 [1,3,12,0,9,8,2,0,7,13,6,5] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step266067 : Forces 13 101 13 [1,3,12,0,9,8,2,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step355814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355816⟩, True.intro⟩, step355817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266068 : Forces 13 101 13 [1,3,0,12,9,8,2,0,7,0,6,5] [] Required := by
  refine priced 41 [(1,p 0xc98a499310718830b4144a083c718838c2),(4,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step266069 : Forces 13 101 13 [1,3,0,0,9,8,2,12,7,0,6,5] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step266070 : Forces 13 101 13 [1,3,0,0,9,8,2,0,7,12,6,5] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step178109 : Forces 13 101 12 [1,3,0,0,9,8,2,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step266066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266067⟩, step266068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266069⟩, True.intro⟩, step266070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110890 : Forces 13 101 11 [1,3,0,0,9,8,2,0,7,0,6,5] [] Required := by
  refine advance 10 12 ?_ step178109
  decide +kernel

theorem step58560 : Forces 13 101 10 [1,3,0,0,9,8,2,0,7,0,6,5] [] Required := by
  refine advance 5 7 ?_ step110890
  decide +kernel

theorem step58561 : Forces 13 101 10 [1,3,0,0,0,8,2,9,7,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58562 : Forces 13 101 10 [1,3,0,0,0,8,2,0,7,9,6,5] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step26973 : Forces 13 101 9 [1,3,0,0,0,8,2,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step58557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58558⟩, step58559⟩, step58560⟩, True.intro⟩, True.intro⟩, step58561⟩, True.intro⟩, step58562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26974 : Forces 13 101 9 [1,3,0,0,0,0,2,8,7,0,6,5] [] Required := by
  refine priced 10000 [(672,p 0x326292314818a3954d134518828c2),(168,p 0xc94a4933cb24418820c2),(84,p 0x14a5112c924318818c2),(421,p 0x52942c924318818c2),(84,p 0x52942c91c318818c2)] ?_
  decide +kernel

theorem step26975 : Forces 13 101 9 [1,3,0,0,0,0,2,0,7,8,6,5] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12323 : Forces 13 101 8 [1,3,0,0,0,0,2,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step26969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26970⟩, step26971⟩, step26972⟩, step26973⟩, True.intro⟩, step26974⟩, True.intro⟩, step26975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26976 : Forces 13 101 9 [1,3,0,0,0,0,2,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step26977 : Forces 13 101 9 [1,3,8,0,0,0,2,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step58563 : Forces 13 101 10 [1,3,0,8,0,0,2,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58564 : Forces 13 101 10 [1,3,9,8,0,0,2,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step110891 : Forces 13 101 11 [1,3,0,8,9,0,2,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step110892 : Forces 13 101 11 [1,3,10,8,9,0,2,0,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step110893 : Forces 13 101 11 [1,3,0,8,9,10,2,0,0,7,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c941c420c24418820c2),(833,p 0x22420e)] ?_
  decide +kernel

theorem step110894 : Forces 13 101 11 [1,3,0,8,9,0,2,10,0,7,6,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b4a0524e44831439882c518828c2),(556,p 0x398c)] ?_
  decide +kernel

theorem step110895 : Forces 13 101 11 [1,3,0,8,9,0,2,0,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step58565 : Forces 13 101 10 [1,3,0,8,9,0,2,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step110891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110892⟩, True.intro⟩, True.intro⟩, step110893⟩, True.intro⟩, step110894⟩, step110895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58566 : Forces 13 101 10 [1,3,0,8,0,9,2,0,0,7,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58567 : Forces 13 101 10 [1,3,0,8,0,0,2,9,0,7,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58568 : Forces 13 101 10 [1,3,0,8,0,0,2,0,9,7,6,5] [] Required := by
  refine priced 10003 [(476,p 0x5cb41c89e39482c518828c2),(953,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step26978 : Forces 13 101 9 [1,3,0,8,0,0,2,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step58563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58564⟩, True.intro⟩, step58565⟩, step58566⟩, True.intro⟩, step58567⟩, step58568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58569 : Forces 13 101 10 [1,3,0,0,8,0,2,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58570 : Forces 13 101 10 [1,3,9,0,8,0,2,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step110896 : Forces 13 101 11 [1,3,0,9,8,0,2,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step110897 : Forces 13 101 11 [1,3,10,9,8,0,2,0,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step110898 : Forces 13 101 11 [1,3,0,9,8,10,2,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step110899 : Forces 13 101 11 [1,3,0,9,8,0,2,10,0,7,6,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b4a0524e44831439882c518828c2),(556,p 0x398c)] ?_
  decide +kernel

theorem step110900 : Forces 13 101 11 [1,3,0,9,8,0,2,0,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step58571 : Forces 13 101 10 [1,3,0,9,8,0,2,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step110896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110897⟩, True.intro⟩, True.intro⟩, step110898⟩, True.intro⟩, step110899⟩, step110900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58572 : Forces 13 101 10 [1,3,0,0,8,9,2,0,0,7,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58573 : Forces 13 101 10 [1,3,0,0,8,0,2,9,0,7,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58574 : Forces 13 101 10 [1,3,0,0,8,0,2,0,9,7,6,5] [] Required := by
  refine priced 10000 [(476,p 0x5cb41c990628f2c518828c2),(318,p 0x5ca41c890628f2c518828c2),(158,p 0x4c941c78e628b24418820c2),(635,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26979 : Forces 13 101 9 [1,3,0,0,8,0,2,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step58569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58570⟩, step58571⟩, True.intro⟩, step58572⟩, True.intro⟩, step58573⟩, step58574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58575 : Forces 13 101 10 [1,3,0,0,0,8,2,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step58576 : Forces 13 101 10 [1,3,9,0,0,8,2,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step58577 : Forces 13 101 10 [1,3,0,9,0,8,2,0,0,7,6,5] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e394824418820c2),(1428,p 0x26890838529418c6)] ?_
  decide +kernel

theorem step58578 : Forces 13 101 10 [1,3,0,0,9,8,2,0,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x551210710830b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step58579 : Forces 13 101 10 [1,3,0,0,0,8,2,9,0,7,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58580 : Forces 13 101 10 [1,3,0,0,0,8,2,0,9,7,6,5] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step26980 : Forces 13 101 9 [1,3,0,0,0,8,2,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step58575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58576⟩, step58577⟩, step58578⟩, True.intro⟩, True.intro⟩, step58579⟩, step58580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26981 : Forces 13 101 9 [1,3,0,0,0,0,2,8,0,7,6,5] [] Required := by
  refine priced 9999 [(833,p 0x192d2816939344f2c518828c2),(417,p 0x12948f2cb1c318818c2),(417,p 0x12948f2c91c318818c2),(416,p 0x7962108)] ?_
  decide +kernel

theorem step26982 : Forces 13 101 9 [1,3,0,0,0,0,2,0,8,7,6,5] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12324 : Forces 13 101 8 [1,3,0,0,0,0,2,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step26976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26977⟩, step26978⟩, step26979⟩, step26980⟩, True.intro⟩, step26981⟩, step26982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5438 : Forces 13 101 7 [1,3,0,0,0,0,2,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step12317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12318⟩, step12319⟩, step12320⟩, step12321⟩, True.intro⟩, step12322⟩, step12323⟩, step12324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127 : Forces 13 101 4 [1,0,3,0,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 10 [(1,p 0xcb2cb299283913cb1483122082),(1,p 0xcb2caa99283913cb14830e1882)] ?_
  decide +kernel

end Pure13L101
