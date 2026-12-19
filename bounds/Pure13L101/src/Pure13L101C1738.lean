import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19496 : Forces 13 101 8 [2,1,0,0,0,0,4,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19497 : Forces 13 101 8 [2,1,7,0,0,0,4,0,0,0,6,5] [] Required := by
  refine priced 5 [(1,p 0x6574c941c89e58841842082102)] ?_
  decide +kernel

theorem step43646 : Forces 13 101 9 [2,1,0,7,0,0,4,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step43647 : Forces 13 101 9 [2,1,8,7,0,0,4,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step43648 : Forces 13 101 9 [2,1,0,7,8,0,4,0,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x32caa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step43649 : Forces 13 101 9 [2,1,0,7,0,8,4,0,0,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step90672 : Forces 13 101 10 [2,1,0,7,0,0,4,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step90673 : Forces 13 101 10 [2,1,9,7,0,0,4,8,0,0,6,5] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step90674 : Forces 13 101 10 [2,1,0,7,9,0,4,8,0,0,6,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step90675 : Forces 13 101 10 [2,1,0,7,0,9,4,8,0,0,6,5] [] Required := by
  refine priced 10002 [(476,p 0x1964c4a05a4e29262241482c518828c2),(953,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step90676 : Forces 13 101 10 [2,1,0,7,0,0,4,8,9,0,6,5] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step153880 : Forces 13 101 11 [2,1,0,7,0,0,4,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step153881 : Forces 13 101 11 [2,1,10,7,0,0,4,8,0,9,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153882 : Forces 13 101 11 [2,1,0,7,10,0,4,8,0,9,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step153883 : Forces 13 101 11 [2,1,0,7,0,10,4,8,0,9,6,5] [] Required := by
  refine priced 10002 [(238,p 0x64c4a05a4e25262241482c518828c2),(238,p 0x64b4a0524e25262241482c518828c2),(953,p 0x2e4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step153884 : Forces 13 101 11 [2,1,0,7,0,0,4,8,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step90677 : Forces 13 101 10 [2,1,0,7,0,0,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step153880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153881⟩, True.intro⟩, step153882⟩, step153883⟩, True.intro⟩, True.intro⟩, step153884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43650 : Forces 13 101 9 [2,1,0,7,0,0,4,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step90672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90673⟩, True.intro⟩, step90674⟩, step90675⟩, True.intro⟩, True.intro⟩, step90676⟩, step90677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43651 : Forces 13 101 9 [2,1,0,7,0,0,4,0,8,0,6,5] [] Required := by
  refine priced 9999 [(492,p 0x3262925ca41c9a239482c518828c2),(164,p 0x3262925ca41c99e39482c518820c2),(164,p 0x32629254941c99e39482c518820c2),(491,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step90678 : Forces 13 101 10 [2,1,0,7,0,0,4,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step90679 : Forces 13 101 10 [2,1,9,7,0,0,4,0,0,8,6,5] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step90680 : Forces 13 101 10 [2,1,0,7,9,0,4,0,0,8,6,5] [] Required := by
  refine priced 8 [(1,p 0xcaa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step153885 : Forces 13 101 11 [2,1,0,7,0,9,4,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step153886 : Forces 13 101 11 [2,1,10,7,0,9,4,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153887 : Forces 13 101 11 [2,1,0,7,10,9,4,0,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step153888 : Forces 13 101 11 [2,1,0,7,0,9,4,10,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step153889 : Forces 13 101 11 [2,1,0,7,0,9,4,0,10,8,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step90681 : Forces 13 101 10 [2,1,0,7,0,9,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step153885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153886⟩, True.intro⟩, step153887⟩, True.intro⟩, True.intro⟩, step153888⟩, step153889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153890 : Forces 13 101 11 [2,1,0,7,0,0,4,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step153891 : Forces 13 101 11 [2,1,10,7,0,0,4,9,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153892 : Forces 13 101 11 [2,1,0,7,10,0,4,9,0,8,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step153893 : Forces 13 101 11 [2,1,0,7,0,10,4,9,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153894 : Forces 13 101 11 [2,1,0,7,0,0,4,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step90682 : Forces 13 101 10 [2,1,0,7,0,0,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step153890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153891⟩, True.intro⟩, step153892⟩, step153893⟩, True.intro⟩, True.intro⟩, step153894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90683 : Forces 13 101 10 [2,1,0,7,0,0,4,0,9,8,6,5] [] Required := by
  refine priced 10001 [(278,p 0x64b41c9a239482c518828c2),(92,p 0x5ca41c89e39482c518828c2),(278,p 0x5ca41c89e39482c518820c2),(741,p 0x4c941c89e314824418820c2),(463,p 0x1a294a)] ?_
  decide +kernel

theorem step43652 : Forces 13 101 9 [2,1,0,7,0,0,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step90678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90679⟩, True.intro⟩, step90680⟩, step90681⟩, True.intro⟩, step90682⟩, step90683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19498 : Forces 13 101 8 [2,1,0,7,0,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step43646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43647⟩, True.intro⟩, step43648⟩, step43649⟩, True.intro⟩, step43650⟩, step43651⟩, step43652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43653 : Forces 13 101 9 [2,1,0,0,7,0,4,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43654 : Forces 13 101 9 [2,1,8,0,7,0,4,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step43655 : Forces 13 101 9 [2,1,0,8,7,0,4,0,0,0,6,5] [] Required := by
  refine priced 10000 [(741,p 0x32cae520e4c831439882c518828c2),(370,p 0x32caa4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step43656 : Forces 13 101 9 [2,1,0,0,7,8,4,0,0,0,6,5] [] Required := by
  refine priced 33 [(1,p 0x32cb2620e29061282913c718838c2),(1,p 0x32caa4a0e250610828f2c518828c2),(3,p 0xcaa990838b1c318818c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step90684 : Forces 13 101 10 [2,1,0,0,7,0,4,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90685 : Forces 13 101 10 [2,1,9,0,7,0,4,8,0,0,6,5] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step90686 : Forces 13 101 10 [2,1,0,9,7,0,4,8,0,0,6,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step90687 : Forces 13 101 10 [2,1,0,0,7,9,4,8,0,0,6,5] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step90688 : Forces 13 101 10 [2,1,0,0,7,0,4,8,9,0,6,5] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step153895 : Forces 13 101 11 [2,1,0,0,7,0,4,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step153896 : Forces 13 101 11 [2,1,10,0,7,0,4,8,0,9,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153897 : Forces 13 101 11 [2,1,0,10,7,0,4,8,0,9,6,5] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step153898 : Forces 13 101 11 [2,1,0,0,7,10,4,8,0,9,6,5] [] Required := by
  refine priced 9999 [(476,p 0x64c4a0624e25261292913c518828c2),(476,p 0x13252812938d24318818c2),(953,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step153899 : Forces 13 101 11 [2,1,0,0,7,0,4,8,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step90689 : Forces 13 101 10 [2,1,0,0,7,0,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step153895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153896⟩, step153897⟩, True.intro⟩, step153898⟩, True.intro⟩, True.intro⟩, step153899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43657 : Forces 13 101 9 [2,1,0,0,7,0,4,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step90684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90685⟩, step90686⟩, True.intro⟩, step90687⟩, True.intro⟩, True.intro⟩, step90688⟩, step90689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90690 : Forces 13 101 10 [2,1,0,0,7,0,4,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90691 : Forces 13 101 10 [2,1,9,0,7,0,4,0,8,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44831468a41852082902),(2,p 0x14a508420318c)] ?_
  decide +kernel

theorem step90692 : Forces 13 101 10 [2,1,0,9,7,0,4,0,8,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step153900 : Forces 13 101 11 [2,1,0,0,7,9,4,0,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step153901 : Forces 13 101 11 [2,1,10,0,7,9,4,0,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153902 : Forces 13 101 11 [2,1,0,10,7,9,4,0,8,0,6,5] [] Required := by
  refine priced 9993 [(206,p 0xc98a499310718830b4144a083c718838c2),(59,p 0xc98a497250712830941442083c718838c2),(1003,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step153903 : Forces 13 101 11 [2,1,0,0,7,9,4,10,8,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step153904 : Forces 13 101 11 [2,1,0,0,7,9,4,0,8,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step90693 : Forces 13 101 10 [2,1,0,0,7,9,4,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step153900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153901⟩, step153902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153903⟩, True.intro⟩, step153904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90694 : Forces 13 101 10 [2,1,0,0,7,0,4,9,8,0,6,5] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step90695 : Forces 13 101 10 [2,1,0,0,7,0,4,0,8,9,6,5] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43658 : Forces 13 101 9 [2,1,0,0,7,0,4,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step90690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90691⟩, step90692⟩, True.intro⟩, step90693⟩, True.intro⟩, step90694⟩, True.intro⟩, step90695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90696 : Forces 13 101 10 [2,1,0,0,7,0,4,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90697 : Forces 13 101 10 [2,1,9,0,7,0,4,0,0,8,6,5] [] Required := by
  refine priced 4 [(1,p 0xba2420e1cc6162106),(1,p 0x2689083873182108)] ?_
  decide +kernel

theorem step90698 : Forces 13 101 10 [2,1,0,9,7,0,4,0,0,8,6,5] [] Required := by
  refine priced 8 [(1,p 0xcaa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step90699 : Forces 13 101 10 [2,1,0,0,7,9,4,0,0,8,6,5] [] Required := by
  refine priced 33 [(1,p 0xcb2620e31061682933c718838c2),(6,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step153905 : Forces 13 101 11 [2,1,0,0,7,0,4,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step153906 : Forces 13 101 11 [2,1,10,0,7,0,4,9,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153907 : Forces 13 101 11 [2,1,0,10,7,0,4,9,0,8,6,5] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step153908 : Forces 13 101 11 [2,1,0,0,7,10,4,9,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153909 : Forces 13 101 11 [2,1,0,0,7,0,4,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step90700 : Forces 13 101 10 [2,1,0,0,7,0,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step153905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153906⟩, step153907⟩, True.intro⟩, step153908⟩, True.intro⟩, True.intro⟩, step153909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90701 : Forces 13 101 10 [2,1,0,0,7,0,4,0,9,8,6,5] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43659 : Forces 13 101 9 [2,1,0,0,7,0,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step90696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90697⟩, step90698⟩, True.intro⟩, step90699⟩, True.intro⟩, step90700⟩, step90701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19499 : Forces 13 101 8 [2,1,0,0,7,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step43653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43654⟩, step43655⟩, True.intro⟩, step43656⟩, True.intro⟩, step43657⟩, step43658⟩, step43659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19500 : Forces 13 101 8 [2,1,0,0,0,7,4,0,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step19501 : Forces 13 101 8 [2,1,0,0,0,0,4,7,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step43660 : Forces 13 101 9 [2,1,0,0,0,0,4,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43661 : Forces 13 101 9 [2,1,8,0,0,0,4,0,7,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step43662 : Forces 13 101 9 [2,1,0,8,0,0,4,0,7,0,6,5] [] Required := by
  refine priced 9999 [(492,p 0x3262925ca41c9a239482c518828c2),(164,p 0x3262925ca41c99e39482c518820c2),(164,p 0x32629254941c99e39482c518820c2),(491,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step90702 : Forces 13 101 10 [2,1,0,0,8,0,4,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90703 : Forces 13 101 10 [2,1,9,0,8,0,4,0,7,0,6,5] [] Required := by
  refine priced 11 [(2,p 0x192d49264a0e3c731458841842082102),(1,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step90704 : Forces 13 101 10 [2,1,0,9,8,0,4,0,7,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step153910 : Forces 13 101 11 [2,1,0,0,8,9,4,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step153911 : Forces 13 101 11 [2,1,10,0,8,9,4,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153912 : Forces 13 101 11 [2,1,0,10,8,9,4,0,7,0,6,5] [] Required := by
  refine priced 9993 [(206,p 0xc98a499310718830b4144a083c718838c2),(59,p 0xc98a497250712830941442083c718838c2),(1003,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step153913 : Forces 13 101 11 [2,1,0,0,8,9,4,10,7,0,6,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step153914 : Forces 13 101 11 [2,1,0,0,8,9,4,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step90705 : Forces 13 101 10 [2,1,0,0,8,9,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step153910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153911⟩, step153912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153913⟩, True.intro⟩, step153914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90706 : Forces 13 101 10 [2,1,0,0,8,0,4,9,7,0,6,5] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step90707 : Forces 13 101 10 [2,1,0,0,8,0,4,0,7,9,6,5] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43663 : Forces 13 101 9 [2,1,0,0,8,0,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step90702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90703⟩, step90704⟩, True.intro⟩, step90705⟩, True.intro⟩, step90706⟩, True.intro⟩, step90707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90708 : Forces 13 101 10 [2,1,0,0,0,8,4,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step90709 : Forces 13 101 10 [2,1,9,0,0,8,4,0,7,0,6,5] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step90710 : Forces 13 101 10 [2,1,0,9,0,8,4,0,7,0,6,5] [] Required := by
  refine priced 10002 [(196,p 0x19314932620e2d062649483c718838c2),(196,p 0x1931492a4a0e250622394824418820c2),(981,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step153915 : Forces 13 101 11 [2,1,0,0,9,8,4,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step153916 : Forces 13 101 11 [2,1,10,0,9,8,4,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153917 : Forces 13 101 11 [2,1,0,10,9,8,4,0,7,0,6,5] [] Required := by
  refine priced 9993 [(206,p 0xc98a499310718830b4144a083c718838c2),(59,p 0xc98a497250712830941442083c718838c2),(1003,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step153918 : Forces 13 101 11 [2,1,0,0,9,8,4,10,7,0,6,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step153919 : Forces 13 101 11 [2,1,0,0,9,8,4,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step90711 : Forces 13 101 10 [2,1,0,0,9,8,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step153915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153916⟩, step153917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153918⟩, True.intro⟩, step153919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90712 : Forces 13 101 10 [2,1,0,0,0,8,4,9,7,0,6,5] [] Required := by
  refine priced 10000 [(155,p 0x19314918a40c51c628c5d334618830c2),(310,p 0x64c524529044f24418820c2),(543,p 0x3262923cd24418820c2),(310,p 0x325a923cd24418820c2),(387,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step90713 : Forces 13 101 10 [2,1,0,0,0,8,4,0,7,9,6,5] [] Required := by
  refine priced 10000 [(222,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(223,p 0x4c941c420c3cd1c318818c2),(444,p 0x26420e34b1c318818c2),(444,p 0x21081a2108)] ?_
  decide +kernel

theorem step43664 : Forces 13 101 9 [2,1,0,0,0,8,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step90708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90709⟩, step90710⟩, step90711⟩, True.intro⟩, True.intro⟩, step90712⟩, True.intro⟩, step90713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43665 : Forces 13 101 9 [2,1,0,0,0,0,4,8,7,0,6,5] [] Required := by
  refine priced 33 [(1,p 0x326292314818a3954cf2c518828c2),(2,p 0x19314918a41344f2c518828c2),(2,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step43666 : Forces 13 101 9 [2,1,0,0,0,0,4,0,7,8,6,5] [] Required := by
  refine priced 9999 [(219,p 0xc9883954cf2c518828c2),(88,p 0xb9483913cd2c518828c2),(1053,p 0x99283913cd24418820c2),(87,p 0x992838f3cb24418820c2),(132,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19502 : Forces 13 101 8 [2,1,0,0,0,0,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step43660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43661⟩, step43662⟩, step43663⟩, step43664⟩, True.intro⟩, step43665⟩, True.intro⟩, step43666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43667 : Forces 13 101 9 [2,1,0,0,0,0,4,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43668 : Forces 13 101 9 [2,1,8,0,0,0,4,0,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step90714 : Forces 13 101 10 [2,1,0,8,0,0,4,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step90715 : Forces 13 101 10 [2,1,9,8,0,0,4,0,0,7,6,5] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step153920 : Forces 13 101 11 [2,1,0,8,9,0,4,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step153921 : Forces 13 101 11 [2,1,10,8,9,0,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step331087 : Forces 13 101 13 [2,1,0,8,9,10,4,0,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331088 : Forces 13 101 13 [2,1,12,8,9,10,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443105 : Forces 13 101 16 [2,1,0,8,9,10,4,12,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443106 : Forces 13 101 16 [2,1,15,8,9,10,4,12,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443107 : Forces 13 101 16 [2,1,0,8,9,10,4,12,15,7,6,5] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step428814 : Forces 13 101 15 [2,1,0,8,9,10,4,12,0,7,6,5] [] Required := by
  refine splitGap ?_ step443105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395353 : Forces 13 101 14 [2,1,0,8,9,10,4,12,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step428814
  decide +kernel

theorem step331089 : Forces 13 101 13 [2,1,0,8,9,10,4,12,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step395353
  decide +kernel

theorem step331090 : Forces 13 101 13 [2,1,0,8,9,10,4,0,12,7,6,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step235341 : Forces 13 101 12 [2,1,0,8,9,10,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step331087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331089⟩, step331090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153922 : Forces 13 101 11 [2,1,0,8,9,10,4,0,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step235341
  decide +kernel

theorem step153923 : Forces 13 101 11 [2,1,0,8,9,0,4,10,0,7,6,5] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step153924 : Forces 13 101 11 [2,1,0,8,9,0,4,0,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step90716 : Forces 13 101 10 [2,1,0,8,9,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step153920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153921⟩, True.intro⟩, True.intro⟩, step153922⟩, True.intro⟩, step153923⟩, step153924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90717 : Forces 13 101 10 [2,1,0,8,0,9,4,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90718 : Forces 13 101 10 [2,1,0,8,0,0,4,9,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90719 : Forces 13 101 10 [2,1,0,8,0,0,4,0,9,7,6,5] [] Required := by
  refine priced 10001 [(278,p 0x64b41c9a239482c518828c2),(92,p 0x5ca41c89e39482c518828c2),(278,p 0x5ca41c89e39482c518820c2),(741,p 0x4c941c89e314824418820c2),(463,p 0x1a294a)] ?_
  decide +kernel

theorem step43669 : Forces 13 101 9 [2,1,0,8,0,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step90714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90715⟩, True.intro⟩, step90716⟩, step90717⟩, True.intro⟩, step90718⟩, step90719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90720 : Forces 13 101 10 [2,1,0,0,8,0,4,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90721 : Forces 13 101 10 [2,1,9,0,8,0,4,0,0,7,6,5] [] Required := by
  refine priced 10002 [(1429,p 0x32990838f1cc5162906),(714,p 0x26890838f18c5162106),(2143,p 0x2689083863182108)] ?_
  decide +kernel

theorem step90722 : Forces 13 101 10 [2,1,0,9,8,0,4,0,0,7,6,5] [] Required := by
  refine priced 10000 [(476,p 0xcae520e4c831439882c518828c2),(476,p 0xcae520e44831439882c518828c2),(477,p 0x55121071e398a1c318818c2)] ?_
  decide +kernel

theorem step90723 : Forces 13 101 10 [2,1,0,0,8,9,4,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90724 : Forces 13 101 10 [2,1,0,0,8,0,4,9,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90725 : Forces 13 101 10 [2,1,0,0,8,0,4,0,9,7,6,5] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43670 : Forces 13 101 9 [2,1,0,0,8,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step90720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90721⟩, step90722⟩, True.intro⟩, step90723⟩, True.intro⟩, step90724⟩, step90725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90726 : Forces 13 101 10 [2,1,0,0,0,8,4,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step90727 : Forces 13 101 10 [2,1,9,0,0,8,4,0,0,7,6,5] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step153925 : Forces 13 101 11 [2,1,0,9,0,8,4,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step153926 : Forces 13 101 11 [2,1,10,9,0,8,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153927 : Forces 13 101 11 [2,1,0,9,10,8,4,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step153928 : Forces 13 101 11 [2,1,0,9,0,8,4,10,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step153929 : Forces 13 101 11 [2,1,0,9,0,8,4,0,10,7,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step90728 : Forces 13 101 10 [2,1,0,9,0,8,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step153925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153926⟩, True.intro⟩, step153927⟩, True.intro⟩, True.intro⟩, step153928⟩, step153929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90729 : Forces 13 101 10 [2,1,0,0,9,8,4,0,0,7,6,5] [] Required := by
  refine priced 33 [(1,p 0xcb2620e31061682933c718838c2),(6,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step90730 : Forces 13 101 10 [2,1,0,0,0,8,4,9,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90731 : Forces 13 101 10 [2,1,0,0,0,8,4,0,9,7,6,5] [] Required := by
  refine priced 10000 [(222,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(223,p 0x4c941c420c3cd1c318818c2),(444,p 0x26420e34b1c318818c2),(444,p 0x21081a2108)] ?_
  decide +kernel

theorem step43671 : Forces 13 101 9 [2,1,0,0,0,8,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step90726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90727⟩, step90728⟩, step90729⟩, True.intro⟩, True.intro⟩, step90730⟩, step90731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90732 : Forces 13 101 10 [2,1,0,0,0,0,4,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step90733 : Forces 13 101 10 [2,1,9,0,0,0,4,8,0,7,6,5] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step153930 : Forces 13 101 11 [2,1,0,9,0,0,4,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step153931 : Forces 13 101 11 [2,1,10,9,0,0,4,8,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153932 : Forces 13 101 11 [2,1,0,9,10,0,4,8,0,7,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step153933 : Forces 13 101 11 [2,1,0,9,0,10,4,8,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step153934 : Forces 13 101 11 [2,1,0,9,0,0,4,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step90734 : Forces 13 101 10 [2,1,0,9,0,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step153930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153931⟩, True.intro⟩, step153932⟩, step153933⟩, True.intro⟩, True.intro⟩, step153934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90735 : Forces 13 101 10 [2,1,0,0,9,0,4,8,0,7,6,5] [] Required := by
  refine priced 10003 [(159,p 0xc98940b49c99062912c518828c2),(476,p 0xc98940b49c990628f2c518828c2),(159,p 0xc96940a49c890628f2c518828c2),(952,p 0x94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step90736 : Forces 13 101 10 [2,1,0,0,0,9,4,8,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90737 : Forces 13 101 10 [2,1,0,0,0,0,4,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step43672 : Forces 13 101 9 [2,1,0,0,0,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step90732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90733⟩, step90734⟩, step90735⟩, step90736⟩, True.intro⟩, True.intro⟩, step90737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43673 : Forces 13 101 9 [2,1,0,0,0,0,4,0,8,7,6,5] [] Required := by
  refine priced 10003 [(278,p 0xc98839344f2c518828c2),(1111,p 0x99283913cd24418820c2),(278,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19503 : Forces 13 101 8 [2,1,0,0,0,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step43667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43668⟩, step43669⟩, step43670⟩, step43671⟩, True.intro⟩, step43672⟩, step43673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8875 : Forces 13 101 7 [2,1,0,0,0,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step19496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19497⟩, step19498⟩, step19499⟩, step19500⟩, True.intro⟩, step19501⟩, step19502⟩, step19503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3356 : Forces 13 101 6 [2,1,0,0,0,0,0,4,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb262504d344f2c518828c2),(1,p 0xcb2cb24a504d13cd24418820c2),(1,p 0xcb2ca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step3357 : Forces 13 101 6 [2,1,5,0,0,0,0,4,0,0,0,0] [] Required := by
  refine priced 10002 [(411,p 0x65965931282a9a268c41852082902),(222,p 0x6596593128269a268c41852082902),(126,p 0x6596592d28268a268a41852082902),(159,p 0x6596572928268a258a41852082902),(601,p 0x196594c94a08a26922106),(32,p 0x196594c94a089a5922106),(31,p 0x6595494a489a294a),(665,p 0x325ad6)] ?_
  decide +kernel

theorem step3358 : Forces 13 101 6 [2,1,0,5,0,0,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(268,p 0x659659312832aa2414834518828c2),(17,p 0x6596593128269a2394834518828c2),(453,p 0x6596593128269a239482c518828c2),(17,p 0x65965931282289e31482c518828c2),(470,p 0x65965525282289a314824418820c2),(25,p 0x32c98a51134b14a41220c4),(59,p 0x1964c528318c),(4178,p 0x6318)] ?_
  decide +kernel

theorem step3359 : Forces 13 101 6 [2,1,0,0,5,0,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(833,p 0x659659312826990628f2c518828c2),(834,p 0x65965325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step3360 : Forces 13 101 6 [2,1,0,0,0,5,0,4,0,0,0,0] [] Required := by
  refine priced 10002 [(139,p 0x65965931282e51cc4d134618830c2),(278,p 0x65965931282a49cc44f34618830c2),(139,p 0x6596592d282649cc44d24418820c2),(138,p 0x65965729282641cc44d24418820c2),(417,p 0x65965729282241cc3cd24418820c2),(278,p 0x65965525282241cc3491c318818c2),(1667,p 0x325ad6)] ?_
  decide +kernel

theorem step3361 : Forces 13 101 6 [2,1,0,0,0,0,5,4,0,0,0,0] [] Required := by
  refine priced 9999 [(61,p 0x659659312818939545134618830c2),(121,p 0x659659312816939545134618830c2),(60,p 0x65965931281693954512c518828c2),(485,p 0x6596592d2814939344d2c518828c2),(485,p 0x659655252812939144b24418820c2),(727,p 0xcae5294),(1697,p 0x325ad6)] ?_
  decide +kernel

theorem step3362 : Forces 13 101 6 [2,1,0,0,0,0,0,4,5,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0x65964c52462905534cf34618828c2),(217,p 0x65964c52452904d33cd2c518820c2),(218,p 0x65964c52452904d33cd24418820c2),(434,p 0x32cb262924cf3cb24418818c2),(1305,p 0x325ad6),(2174,p 0x6318)] ?_
  decide +kernel

theorem step3363 : Forces 13 101 6 [2,1,0,0,0,0,0,4,0,5,0,0] [] Required := by
  refine priced 10003 [(556,p 0x659316a32625055344f2c518828c2),(555,p 0x659316a2e52504513cd24418820c2),(556,p 0x659316a264a5044f34b1c318818c2),(555,p 0x325ad6)] ?_
  decide +kernel

end Pure13L101
