import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36788 : Forces 13 101 9 [1,4,0,0,0,3,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step77655 : Forces 13 101 10 [1,4,8,0,0,3,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step77656 : Forces 13 101 10 [1,4,8,9,0,3,7,0,6,0,0,2] [] Required := by
  refine priced 137 [(2,p 0x32c98a49525071283111ca40c51852882942),(5,p 0x6593149264a0e25061e3148),(13,p 0x6593149264a0e21061e3148),(5,p 0x6572949264a0e21061e3148),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step77657 : Forces 13 101 10 [1,4,8,0,9,3,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step77658 : Forces 13 101 10 [1,4,8,0,0,3,7,9,6,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x64a5286922106)] ?_
  decide +kernel

theorem step77659 : Forces 13 101 10 [1,4,8,0,0,3,7,0,6,9,0,2] [] Required := by
  refine priced 9998 [(161,p 0x3262d4316932520e29062678e41862083102),(645,p 0x3262d431692a4a0e25061e68841842082102),(484,p 0x3262d43169264a0e21061e68841842082102),(968,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step77660 : Forces 13 101 10 [1,4,8,0,0,3,7,0,6,0,9,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step36789 : Forces 13 101 9 [1,4,8,0,0,3,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step77655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77656⟩, step77657⟩, True.intro⟩, True.intro⟩, step77658⟩, True.intro⟩, step77659⟩, step77660⟩, True.intro⟩
  decide +kernel

theorem step36790 : Forces 13 101 9 [1,4,0,8,0,3,7,0,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step77661 : Forces 13 101 10 [1,4,0,0,8,3,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step77662 : Forces 13 101 10 [1,4,9,0,8,3,7,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290712830941478e41862083102),(1429,p 0x1954a5244210)] ?_
  decide +kernel

theorem step77663 : Forces 13 101 10 [1,4,0,9,8,3,7,0,6,0,0,2] [] Required := by
  refine priced 9999 [(226,p 0x32c98a499310718830c4144a083c718838c2),(317,p 0x32c98a499290714830a41442083c718838c2),(271,p 0x1964a52442101c318818c2),(1041,p 0x64a52818c6)] ?_
  decide +kernel

theorem step77664 : Forces 13 101 10 [1,4,0,0,8,3,7,9,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step77665 : Forces 13 101 10 [1,4,0,0,8,3,7,0,6,9,0,2] [] Required := by
  refine priced 9999 [(308,p 0x3262d4316932620e2d061482913c718838c2),(307,p 0x3262d4316932520e290612828f3c618830c2),(462,p 0x192d6a1084091c318818c2),(2769,p 0x5ad6)] ?_
  decide +kernel

theorem step77666 : Forces 13 101 10 [1,4,0,0,8,3,7,0,6,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36791 : Forces 13 101 9 [1,4,0,0,8,3,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step77661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77662⟩, step77663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77664⟩, True.intro⟩, step77665⟩, step77666⟩, True.intro⟩
  decide +kernel

theorem step36792 : Forces 13 101 9 [1,4,0,0,0,3,7,8,6,0,0,2] [] Required := by
  refine priced 10001 [(187,p 0x659314918a40c51c628c55344718838c2),(187,p 0x659314914a40a51c528c4cd24418820c2),(841,p 0xcb262923cd24418820c2),(280,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step77667 : Forces 13 101 10 [1,4,0,0,0,3,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step77668 : Forces 13 101 10 [1,4,9,0,0,3,7,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step77669 : Forces 13 101 10 [1,4,0,9,0,3,7,0,6,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step214782 : Forces 13 101 12 [1,4,0,0,9,3,7,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step214783 : Forces 13 101 12 [1,4,11,0,9,3,7,0,6,8,0,2] [] Required := by
  refine priced 9998 [(357,p 0x19316a18b499310718830a41498e41872083902),(2857,p 0x18b5884202108)] ?_
  decide +kernel

theorem step214784 : Forces 13 101 12 [1,4,0,11,9,3,7,0,6,8,0,2] [] Required := by
  refine priced 50 [(2,p 0x19316a18b499290714830a41442083c618830c2),(4,p 0x64c5a862d24c941c420c24418820c2),(5,p 0x62d6)] ?_
  decide +kernel

theorem step214785 : Forces 13 101 12 [1,4,0,0,9,3,7,11,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step214786 : Forces 13 101 12 [1,4,0,0,9,3,7,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step137906 : Forces 13 101 11 [1,4,0,0,9,3,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step214782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214783⟩, step214784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214785⟩, True.intro⟩, True.intro⟩, step214786⟩, True.intro⟩
  decide +kernel

theorem step77670 : Forces 13 101 10 [1,4,0,0,9,3,7,0,6,8,0,2] [] Required := by
  refine advance 5 7 ?_ step137906
  decide +kernel

theorem step77671 : Forces 13 101 10 [1,4,0,0,0,3,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step307399 : Forces 13 101 13 [1,4,0,0,0,3,7,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307400 : Forces 13 101 13 [1,4,12,0,0,3,7,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step379857 : Forces 13 101 14 [1,4,0,12,0,3,7,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379858 : Forces 13 101 14 [1,4,13,12,0,3,7,0,6,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step379859 : Forces 13 101 14 [1,4,0,12,13,3,7,0,6,8,9,2] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step379860 : Forces 13 101 14 [1,4,0,12,0,3,7,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step307401 : Forces 13 101 13 [1,4,0,12,0,3,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step379857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379858⟩, True.intro⟩, step379859⟩, True.intro⟩, True.intro⟩, step379860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307402 : Forces 13 101 13 [1,4,0,0,12,3,7,0,6,8,9,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d24318818c2)] ?_
  decide +kernel

theorem step307403 : Forces 13 101 13 [1,4,0,0,0,3,7,12,6,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step214787 : Forces 13 101 12 [1,4,0,0,0,3,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step307399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307400⟩, step307401⟩, step307402⟩, True.intro⟩, True.intro⟩, step307403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137907 : Forces 13 101 11 [1,4,0,0,0,3,7,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step214787
  decide +kernel

theorem step77672 : Forces 13 101 10 [1,4,0,0,0,3,7,0,6,8,9,2] [] Required := by
  refine advance 5 7 ?_ step137907
  decide +kernel

theorem step36793 : Forces 13 101 9 [1,4,0,0,0,3,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step77667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77668⟩, step77669⟩, step77670⟩, True.intro⟩, True.intro⟩, step77671⟩, True.intro⟩, True.intro⟩, step77672⟩, True.intro⟩
  decide +kernel

theorem step36794 : Forces 13 101 9 [1,4,0,0,0,3,7,0,6,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16456 : Forces 13 101 8 [1,4,0,0,0,3,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step36788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36789⟩, step36790⟩, step36791⟩, True.intro⟩, True.intro⟩, step36792⟩, True.intro⟩, step36793⟩, step36794⟩, True.intro⟩
  decide +kernel

theorem step36795 : Forces 13 101 9 [1,4,0,0,0,3,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step36796 : Forces 13 101 9 [1,4,8,0,0,3,0,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step77673 : Forces 13 101 10 [1,4,0,8,0,3,0,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77674 : Forces 13 101 10 [1,4,9,8,0,3,0,7,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step77675 : Forces 13 101 10 [1,4,0,8,9,3,0,7,6,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step77676 : Forces 13 101 10 [1,4,0,8,0,3,9,7,6,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step77677 : Forces 13 101 10 [1,4,0,8,0,3,0,7,6,9,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137908 : Forces 13 101 11 [1,4,0,8,0,3,0,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307404 : Forces 13 101 13 [1,4,10,8,0,3,0,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307405 : Forces 13 101 13 [1,4,10,8,12,3,0,7,6,0,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step307406 : Forces 13 101 13 [1,4,10,8,0,3,12,7,6,0,9,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step307407 : Forces 13 101 13 [1,4,10,8,0,3,0,7,6,12,9,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step214788 : Forces 13 101 12 [1,4,10,8,0,3,0,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step307404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307405⟩, True.intro⟩, step307406⟩, True.intro⟩, True.intro⟩, step307407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137909 : Forces 13 101 11 [1,4,10,8,0,3,0,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step214788
  decide +kernel

theorem step137910 : Forces 13 101 11 [1,4,0,8,10,3,0,7,6,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step137911 : Forces 13 101 11 [1,4,0,8,0,3,10,7,6,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step137912 : Forces 13 101 11 [1,4,0,8,0,3,0,7,6,10,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x1324e61e31482c418820c2),(1428,p 0x294a)] ?_
  decide +kernel

theorem step77678 : Forces 13 101 10 [1,4,0,8,0,3,0,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step137908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137909⟩, True.intro⟩, step137910⟩, True.intro⟩, step137911⟩, True.intro⟩, True.intro⟩, step137912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36797 : Forces 13 101 9 [1,4,0,8,0,3,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step77673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77674⟩, True.intro⟩, step77675⟩, True.intro⟩, step77676⟩, True.intro⟩, True.intro⟩, step77677⟩, step77678⟩, True.intro⟩
  decide +kernel

theorem step77679 : Forces 13 101 10 [1,4,0,0,8,3,0,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step77680 : Forces 13 101 10 [1,4,9,0,8,3,0,7,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step77681 : Forces 13 101 10 [1,4,0,9,8,3,0,7,6,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step77682 : Forces 13 101 10 [1,4,0,0,8,3,9,7,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step77683 : Forces 13 101 10 [1,4,0,0,8,3,0,7,6,9,0,2] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316918b41528e612728d34618830c2),(333,p 0x3262d4316918b41324e610728d24418820c2)] ?_
  decide +kernel

theorem step77684 : Forces 13 101 10 [1,4,0,0,8,3,0,7,6,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36798 : Forces 13 101 9 [1,4,0,0,8,3,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step77679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77680⟩, step77681⟩, True.intro⟩, True.intro⟩, step77682⟩, True.intro⟩, True.intro⟩, step77683⟩, step77684⟩, True.intro⟩
  decide +kernel

theorem step36799 : Forces 13 101 9 [1,4,0,0,0,3,8,7,6,0,0,2] [] Required := by
  refine priced 10001 [(187,p 0x659314918a40c51c628c55344718838c2),(187,p 0x659314914a40a51c528c4cd24418820c2),(841,p 0xcb262923cd24418820c2),(280,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step36800 : Forces 13 101 9 [1,4,0,0,0,3,0,7,6,8,0,2] [] Required := by
  refine priced 10001 [(268,p 0x64c5a862d231682a51cc4cd34618830c2),(89,p 0x64c5a862d231682a49cc44d2c418820c2),(804,p 0x64c5a862d231682649cc3cd2c418820c2),(89,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step77685 : Forces 13 101 10 [1,4,0,0,0,3,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77686 : Forces 13 101 10 [1,4,9,0,0,3,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step214789 : Forces 13 101 12 [1,4,0,9,0,3,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307408 : Forces 13 101 13 [1,4,11,9,0,3,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307409 : Forces 13 101 13 [1,4,11,9,12,3,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307410 : Forces 13 101 13 [1,4,11,9,0,3,12,7,6,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step307411 : Forces 13 101 13 [1,4,11,9,0,3,0,7,6,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step214790 : Forces 13 101 12 [1,4,11,9,0,3,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step307408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307409⟩, True.intro⟩, step307410⟩, True.intro⟩, True.intro⟩, step307411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307412 : Forces 13 101 13 [1,4,0,9,11,3,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307413 : Forces 13 101 13 [1,4,12,9,11,3,0,7,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307414 : Forces 13 101 13 [1,4,0,9,11,3,12,7,6,0,8,2] [] Required := by
  refine priced 9999 [(678,p 0x19314918a40a51c528c34618830c2),(169,p 0x64c52452901c318818c2),(1356,p 0xa52818c6)] ?_
  decide +kernel

theorem step307415 : Forces 13 101 13 [1,4,0,9,11,3,0,7,6,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step214791 : Forces 13 101 12 [1,4,0,9,11,3,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step307412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307414⟩, True.intro⟩, True.intro⟩, step307415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307416 : Forces 13 101 13 [1,4,0,9,0,3,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307417 : Forces 13 101 13 [1,4,12,9,0,3,11,7,6,0,8,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step307418 : Forces 13 101 13 [1,4,0,9,12,3,11,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step307419 : Forces 13 101 13 [1,4,0,9,0,3,11,7,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step214792 : Forces 13 101 12 [1,4,0,9,0,3,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step307416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307417⟩, True.intro⟩, step307418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214793 : Forces 13 101 12 [1,4,0,9,0,3,0,7,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step137913 : Forces 13 101 11 [1,4,0,9,0,3,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step214789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214790⟩, True.intro⟩, step214791⟩, True.intro⟩, step214792⟩, True.intro⟩, True.intro⟩, step214793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77687 : Forces 13 101 10 [1,4,0,9,0,3,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137913
  decide +kernel

theorem step214794 : Forces 13 101 12 [1,4,0,0,9,3,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step419832 : Forces 13 101 15 [1,4,11,0,9,3,0,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step419833 : Forces 13 101 15 [1,4,11,14,9,3,0,7,6,0,8,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step419834 : Forces 13 101 15 [1,4,11,0,9,3,14,7,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449977 : Forces 13 101 18 [1,4,11,0,9,3,0,7,6,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449978 : Forces 13 101 18 [1,4,11,17,9,3,0,7,6,14,8,2] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step449979 : Forces 13 101 18 [1,4,11,0,9,3,17,7,6,14,8,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step447053 : Forces 13 101 17 [1,4,11,0,9,3,0,7,6,14,8,2] [] Required := by
  refine splitGap ?_ step449977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449978⟩, True.intro⟩, True.intro⟩, step449979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439190 : Forces 13 101 16 [1,4,11,0,9,3,0,7,6,14,8,2] [] Required := by
  refine advance 0 3 ?_ step447053
  decide +kernel

theorem step419835 : Forces 13 101 15 [1,4,11,0,9,3,0,7,6,14,8,2] [] Required := by
  refine advance 1 3 ?_ step439190
  decide +kernel

theorem step379861 : Forces 13 101 14 [1,4,11,0,9,3,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step419832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419833⟩, True.intro⟩, True.intro⟩, step419834⟩, True.intro⟩, True.intro⟩, step419835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307420 : Forces 13 101 13 [1,4,11,0,9,3,0,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step379861
  decide +kernel

theorem step214795 : Forces 13 101 12 [1,4,11,0,9,3,0,7,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step307420
  decide +kernel

theorem step214796 : Forces 13 101 12 [1,4,0,11,9,3,0,7,6,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step214797 : Forces 13 101 12 [1,4,0,0,9,3,11,7,6,0,8,2] [] Required := by
  refine priced 9999 [(465,p 0xc98a48c520628e314614a29334618830c2),(155,p 0x64c5246290294714a31134618830c2),(853,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step419836 : Forces 13 101 15 [1,4,0,0,9,3,0,7,6,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step419837 : Forces 13 101 15 [1,4,14,0,9,3,0,7,6,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step439191 : Forces 13 101 16 [1,4,0,14,9,3,0,7,6,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step439192 : Forces 13 101 16 [1,4,15,14,9,3,0,7,6,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step439193 : Forces 13 101 16 [1,4,0,14,9,3,15,7,6,11,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step419838 : Forces 13 101 15 [1,4,0,14,9,3,0,7,6,11,8,2] [] Required := by
  refine splitGap ?_ step439191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419839 : Forces 13 101 15 [1,4,0,0,9,3,14,7,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step379862 : Forces 13 101 14 [1,4,0,0,9,3,0,7,6,11,8,2] [] Required := by
  refine splitGap ?_ step419836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419837⟩, step419838⟩, True.intro⟩, True.intro⟩, step419839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307421 : Forces 13 101 13 [1,4,0,0,9,3,0,7,6,11,8,2] [] Required := by
  refine advance 7 9 ?_ step379862
  decide +kernel

theorem step214798 : Forces 13 101 12 [1,4,0,0,9,3,0,7,6,11,8,2] [] Required := by
  refine advance 4 6 ?_ step307421
  decide +kernel

theorem step137914 : Forces 13 101 11 [1,4,0,0,9,3,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step214794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214795⟩, step214796⟩, True.intro⟩, True.intro⟩, step214797⟩, True.intro⟩, True.intro⟩, step214798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77688 : Forces 13 101 10 [1,4,0,0,9,3,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137914
  decide +kernel

theorem step77689 : Forces 13 101 10 [1,4,0,0,0,3,9,7,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step77690 : Forces 13 101 10 [1,4,0,0,0,3,0,7,6,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step36801 : Forces 13 101 9 [1,4,0,0,0,3,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step77685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77686⟩, step77687⟩, step77688⟩, True.intro⟩, step77689⟩, True.intro⟩, True.intro⟩, step77690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16457 : Forces 13 101 8 [1,4,0,0,0,3,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step36795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36796⟩, step36797⟩, step36798⟩, True.intro⟩, step36799⟩, True.intro⟩, True.intro⟩, step36800⟩, step36801⟩, True.intro⟩
  decide +kernel

theorem step36802 : Forces 13 101 9 [1,4,0,0,0,3,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step36803 : Forces 13 101 9 [1,4,8,0,0,3,0,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step77691 : Forces 13 101 10 [1,4,0,8,0,3,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77692 : Forces 13 101 10 [1,4,9,8,0,3,0,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step137915 : Forces 13 101 11 [1,4,0,8,9,3,0,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step137916 : Forces 13 101 11 [1,4,10,8,9,3,0,0,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step137917 : Forces 13 101 11 [1,4,0,8,9,3,10,0,6,7,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step137918 : Forces 13 101 11 [1,4,0,8,9,3,0,10,6,7,0,2] [] Required := by
  refine priced 9996 [(185,p 0x19316a18b48c5a0c98730a39449c834618830c2),(648,p 0x19316a18b48c5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step137919 : Forces 13 101 11 [1,4,0,8,9,3,0,0,6,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77693 : Forces 13 101 10 [1,4,0,8,9,3,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step137915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137917⟩, step137918⟩, True.intro⟩, True.intro⟩, step137919⟩, True.intro⟩
  decide +kernel

theorem step77694 : Forces 13 101 10 [1,4,0,8,0,3,9,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step77695 : Forces 13 101 10 [1,4,0,8,0,3,0,9,6,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137920 : Forces 13 101 11 [1,4,0,8,0,3,0,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137921 : Forces 13 101 11 [1,4,10,8,0,3,0,0,6,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step137922 : Forces 13 101 11 [1,4,0,8,10,3,0,0,6,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step137923 : Forces 13 101 11 [1,4,0,8,0,3,10,0,6,7,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step137924 : Forces 13 101 11 [1,4,0,8,0,3,0,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step77696 : Forces 13 101 10 [1,4,0,8,0,3,0,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step137920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137921⟩, True.intro⟩, step137922⟩, True.intro⟩, step137923⟩, step137924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36804 : Forces 13 101 9 [1,4,0,8,0,3,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step77691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77692⟩, True.intro⟩, step77693⟩, True.intro⟩, step77694⟩, step77695⟩, True.intro⟩, True.intro⟩, step77696⟩, True.intro⟩
  decide +kernel

theorem step77697 : Forces 13 101 10 [1,4,0,0,8,3,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step77698 : Forces 13 101 10 [1,4,9,0,8,3,0,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step77699 : Forces 13 101 10 [1,4,0,9,8,3,0,0,6,7,0,2] [] Required := by
  refine priced 10002 [(294,p 0x3262d4316932a94730939441c834618830c2),(294,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b4953c739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step137925 : Forces 13 101 11 [1,4,0,0,8,3,9,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step137926 : Forces 13 101 11 [1,4,10,0,8,3,9,0,6,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b499290714830a41478e41862083102),(3,p 0xc98b5094202908)] ?_
  decide +kernel

theorem step137927 : Forces 13 101 11 [1,4,0,10,8,3,9,0,6,7,0,2] [] Required := by
  refine priced 10000 [(526,p 0x19316a18b499290714830941442083c618830c2),(527,p 0x64c5a862d24c941c420c24418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step137928 : Forces 13 101 11 [1,4,0,0,8,3,9,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step137929 : Forces 13 101 11 [1,4,0,0,8,3,9,0,6,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77700 : Forces 13 101 10 [1,4,0,0,8,3,9,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step137925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137926⟩, step137927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137928⟩, True.intro⟩, True.intro⟩, step137929⟩, True.intro⟩
  decide +kernel

theorem step77701 : Forces 13 101 10 [1,4,0,0,8,3,0,9,6,7,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step77702 : Forces 13 101 10 [1,4,0,0,8,3,0,0,6,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36805 : Forces 13 101 9 [1,4,0,0,8,3,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step77697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77698⟩, step77699⟩, True.intro⟩, True.intro⟩, step77700⟩, step77701⟩, True.intro⟩, True.intro⟩, step77702⟩, True.intro⟩
  decide +kernel

theorem step77703 : Forces 13 101 10 [1,4,0,0,0,3,8,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step77704 : Forces 13 101 10 [1,4,9,0,0,3,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step77705 : Forces 13 101 10 [1,4,0,9,0,3,8,0,6,7,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step137930 : Forces 13 101 11 [1,4,0,0,9,3,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step137931 : Forces 13 101 11 [1,4,10,0,9,3,8,0,6,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b495290712830941478c41852082902),(1,p 0x3262d44c841c2908),(3,p 0x18b5884202108)] ?_
  decide +kernel

theorem step137932 : Forces 13 101 11 [1,4,0,10,9,3,8,0,6,7,0,2] [] Required := by
  refine priced 10000 [(526,p 0x19316a18b499290714830941442083c618830c2),(527,p 0x64c5a862d24c941c420c24418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step137933 : Forces 13 101 11 [1,4,0,0,9,3,8,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step137934 : Forces 13 101 11 [1,4,0,0,9,3,8,0,6,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77706 : Forces 13 101 10 [1,4,0,0,9,3,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step137930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137931⟩, step137932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137933⟩, True.intro⟩, True.intro⟩, step137934⟩, True.intro⟩
  decide +kernel

theorem step77707 : Forces 13 101 10 [1,4,0,0,0,3,8,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step77708 : Forces 13 101 10 [1,4,0,0,0,3,8,0,6,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36806 : Forces 13 101 9 [1,4,0,0,0,3,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step77703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77704⟩, step77705⟩, step77706⟩, True.intro⟩, True.intro⟩, step77707⟩, True.intro⟩, True.intro⟩, step77708⟩, True.intro⟩
  decide +kernel

theorem step36807 : Forces 13 101 9 [1,4,0,0,0,3,0,8,6,7,0,2] [] Required := by
  refine priced 10001 [(268,p 0x64c5a862d231682a51cc4cd34618830c2),(89,p 0x64c5a862d231682a49cc44d2c418820c2),(804,p 0x64c5a862d231682649cc3cd2c418820c2),(89,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step36808 : Forces 13 101 9 [1,4,0,0,0,3,0,0,6,7,8,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16458 : Forces 13 101 8 [1,4,0,0,0,3,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step36802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36803⟩, step36804⟩, step36805⟩, True.intro⟩, step36806⟩, step36807⟩, True.intro⟩, True.intro⟩, step36808⟩, True.intro⟩
  decide +kernel

theorem step36809 : Forces 13 101 9 [1,4,0,0,0,3,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step137935 : Forces 13 101 11 [1,4,8,0,0,3,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step214799 : Forces 13 101 12 [1,4,8,10,0,3,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step214800 : Forces 13 101 12 [1,4,8,10,11,3,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step439194 : Forces 13 101 16 [1,4,8,10,0,3,11,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step439195 : Forces 13 101 16 [1,4,8,10,15,3,11,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step447054 : Forces 13 101 17 [1,4,8,10,0,3,11,15,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447055 : Forces 13 101 17 [1,4,8,10,16,3,11,15,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step447056 : Forces 13 101 17 [1,4,8,10,0,3,11,15,6,16,7,2] [] Required := by
  refine collision 0 4 9 11 23 ?_
  decide +kernel

theorem step439196 : Forces 13 101 16 [1,4,8,10,0,3,11,15,6,0,7,2] [] Required := by
  refine splitGap ?_ step447054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439197 : Forces 13 101 16 [1,4,8,10,0,3,11,0,6,15,7,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step419840 : Forces 13 101 15 [1,4,8,10,0,3,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step439194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439195⟩, True.intro⟩, True.intro⟩, step439196⟩, True.intro⟩, step439197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379863 : Forces 13 101 14 [1,4,8,10,0,3,11,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step419840
  decide +kernel

theorem step307422 : Forces 13 101 13 [1,4,8,10,0,3,11,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step379863
  decide +kernel

theorem step214801 : Forces 13 101 12 [1,4,8,10,0,3,11,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step307422
  decide +kernel

theorem step419841 : Forces 13 101 15 [1,4,8,10,0,3,0,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step419842 : Forces 13 101 15 [1,4,8,10,14,3,0,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step419843 : Forces 13 101 15 [1,4,8,10,0,3,14,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step419844 : Forces 13 101 15 [1,4,8,10,0,3,0,11,6,14,7,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step379864 : Forces 13 101 14 [1,4,8,10,0,3,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step419841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419842⟩, True.intro⟩, step419843⟩, True.intro⟩, True.intro⟩, step419844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307423 : Forces 13 101 13 [1,4,8,10,0,3,0,11,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step379864
  decide +kernel

theorem step214802 : Forces 13 101 12 [1,4,8,10,0,3,0,11,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step307423
  decide +kernel

theorem step214803 : Forces 13 101 12 [1,4,8,10,0,3,0,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step137936 : Forces 13 101 11 [1,4,8,10,0,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step214799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214800⟩, True.intro⟩, step214801⟩, step214802⟩, True.intro⟩, step214803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137937 : Forces 13 101 11 [1,4,8,0,10,3,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step137938 : Forces 13 101 11 [1,4,8,0,0,3,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step214804 : Forces 13 101 12 [1,4,8,0,0,3,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step419845 : Forces 13 101 15 [1,4,8,11,0,3,0,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step439198 : Forces 13 101 16 [1,4,8,11,14,3,0,10,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439199 : Forces 13 101 16 [1,4,8,11,14,3,15,10,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step439200 : Forces 13 101 16 [1,4,8,11,14,3,0,10,6,15,7,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step419846 : Forces 13 101 15 [1,4,8,11,14,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step439198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439199⟩, True.intro⟩, True.intro⟩, step439200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419847 : Forces 13 101 15 [1,4,8,11,0,3,14,10,6,0,7,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step419848 : Forces 13 101 15 [1,4,8,11,0,3,0,10,6,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step379865 : Forces 13 101 14 [1,4,8,11,0,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step419845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419846⟩, True.intro⟩, step419847⟩, True.intro⟩, True.intro⟩, step419848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307424 : Forces 13 101 13 [1,4,8,11,0,3,0,10,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step379865
  decide +kernel

theorem step214805 : Forces 13 101 12 [1,4,8,11,0,3,0,10,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step307424
  decide +kernel

theorem step214806 : Forces 13 101 12 [1,4,8,0,11,3,0,10,6,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x52943c73982108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step214807 : Forces 13 101 12 [1,4,8,0,0,3,11,10,6,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x294a1a2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step214808 : Forces 13 101 12 [1,4,8,0,0,3,0,10,6,11,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x111ce61a58841842082102),(2857,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step137939 : Forces 13 101 11 [1,4,8,0,0,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step214804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214805⟩, step214806⟩, True.intro⟩, step214807⟩, True.intro⟩, True.intro⟩, step214808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137940 : Forces 13 101 11 [1,4,8,0,0,3,0,0,6,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step77709 : Forces 13 101 10 [1,4,8,0,0,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step137935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137936⟩, step137937⟩, True.intro⟩, step137938⟩, step137939⟩, True.intro⟩, step137940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36810 : Forces 13 101 9 [1,4,8,0,0,3,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77709
  decide +kernel

end Pure13L101
