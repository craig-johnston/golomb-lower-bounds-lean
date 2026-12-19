import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32609 : Forces 13 101 9 [1,3,0,0,0,6,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step32610 : Forces 13 101 9 [1,3,8,0,0,6,5,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step69765 : Forces 13 101 10 [1,3,0,8,0,6,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69766 : Forces 13 101 10 [1,3,9,8,0,6,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6593149264a0e21061e3148),(1,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step69767 : Forces 13 101 10 [1,3,0,8,9,6,5,0,7,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step69768 : Forces 13 101 10 [1,3,0,8,0,6,5,9,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step69769 : Forces 13 101 10 [1,3,0,8,0,6,5,0,7,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69770 : Forces 13 101 10 [1,3,0,8,0,6,5,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32611 : Forces 13 101 9 [1,3,0,8,0,6,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69766⟩, True.intro⟩, step69767⟩, True.intro⟩, True.intro⟩, step69768⟩, True.intro⟩, step69769⟩, step69770⟩, True.intro⟩
  decide +kernel

theorem step69771 : Forces 13 101 10 [1,3,0,0,8,6,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69772 : Forces 13 101 10 [1,3,9,0,8,6,5,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830841478c41852082902),(834,p 0x32a94a4884202108),(1666,p 0x64a5284210)] ?_
  decide +kernel

theorem step69773 : Forces 13 101 10 [1,3,0,9,8,6,5,0,7,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69774 : Forces 13 101 10 [1,3,0,0,8,6,5,9,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step127009 : Forces 13 101 11 [1,3,0,0,8,6,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step127010 : Forces 13 101 11 [1,3,10,0,8,6,5,0,7,9,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step127011 : Forces 13 101 11 [1,3,0,10,8,6,5,0,7,9,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a18b499310714830a4144a083c718838c2),(3,p 0x64c5a862d24c941c420c24418820c2),(5,p 0x5ad6)] ?_
  decide +kernel

theorem step127012 : Forces 13 101 11 [1,3,0,0,8,6,5,10,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step127013 : Forces 13 101 11 [1,3,0,0,8,6,5,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step69775 : Forces 13 101 10 [1,3,0,0,8,6,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step127009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127010⟩, step127011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127012⟩, True.intro⟩, True.intro⟩, step127013⟩, True.intro⟩
  decide +kernel

theorem step69776 : Forces 13 101 10 [1,3,0,0,8,6,5,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32612 : Forces 13 101 9 [1,3,0,0,8,6,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69772⟩, step69773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69774⟩, True.intro⟩, step69775⟩, step69776⟩, True.intro⟩
  decide +kernel

theorem step32613 : Forces 13 101 9 [1,3,0,0,0,6,5,8,7,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step69777 : Forces 13 101 10 [1,3,0,0,0,6,5,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127014 : Forces 13 101 11 [1,3,9,0,0,6,5,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step127015 : Forces 13 101 11 [1,3,9,10,0,6,5,0,7,8,0,2] [] Required := by
  refine priced 10003 [(278,p 0x19316a18b49529071483111ca40c51852882942),(92,p 0x3262d431692a520e25061e3148),(1297,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step127016 : Forces 13 101 11 [1,3,9,0,10,6,5,0,7,8,0,2] [] Required := by
  refine priced 10006 [(385,p 0x19316a18b499290714830a41488e41872083902),(3461,p 0x18b5884202108)] ?_
  decide +kernel

theorem step127017 : Forces 13 101 11 [1,3,9,0,0,6,5,10,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step127018 : Forces 13 101 11 [1,3,9,0,0,6,5,0,7,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69778 : Forces 13 101 10 [1,3,9,0,0,6,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step127014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127015⟩, step127016⟩, True.intro⟩, True.intro⟩, step127017⟩, True.intro⟩, True.intro⟩, step127018⟩, True.intro⟩
  decide +kernel

theorem step69779 : Forces 13 101 10 [1,3,0,9,0,6,5,0,7,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69780 : Forces 13 101 10 [1,3,0,0,9,6,5,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step69781 : Forces 13 101 10 [1,3,0,0,0,6,5,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69782 : Forces 13 101 10 [1,3,0,0,0,6,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32614 : Forces 13 101 9 [1,3,0,0,0,6,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step69777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69778⟩, step69779⟩, step69780⟩, True.intro⟩, True.intro⟩, step69781⟩, True.intro⟩, True.intro⟩, step69782⟩, True.intro⟩
  decide +kernel

theorem step69783 : Forces 13 101 10 [1,3,0,0,0,6,5,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step69784 : Forces 13 101 10 [1,3,9,0,0,6,5,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step291631 : Forces 13 101 13 [1,3,0,9,0,6,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step370408 : Forces 13 101 14 [1,3,12,9,0,6,5,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step370409 : Forces 13 101 14 [1,3,12,9,13,6,5,0,7,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step370410 : Forces 13 101 14 [1,3,12,9,0,6,5,13,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step370411 : Forces 13 101 14 [1,3,12,9,0,6,5,0,7,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step291632 : Forces 13 101 13 [1,3,12,9,0,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step370408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370409⟩, True.intro⟩, True.intro⟩, step370410⟩, True.intro⟩, step370411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370412 : Forces 13 101 14 [1,3,0,9,12,6,5,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414842 : Forces 13 101 15 [1,3,13,9,12,6,5,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step414843 : Forces 13 101 15 [1,3,13,9,12,6,5,14,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step414844 : Forces 13 101 15 [1,3,13,9,12,6,5,0,7,14,8,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step370413 : Forces 13 101 14 [1,3,13,9,12,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step414842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414843⟩, True.intro⟩, step414844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370414 : Forces 13 101 14 [1,3,0,9,12,6,5,13,7,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370415 : Forces 13 101 14 [1,3,0,9,12,6,5,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step291633 : Forces 13 101 13 [1,3,0,9,12,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step370412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370414⟩, True.intro⟩, step370415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370416 : Forces 13 101 14 [1,3,0,9,0,6,5,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370417 : Forces 13 101 14 [1,3,13,9,0,6,5,12,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370418 : Forces 13 101 14 [1,3,0,9,13,6,5,12,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step370419 : Forces 13 101 14 [1,3,0,9,0,6,5,12,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291634 : Forces 13 101 13 [1,3,0,9,0,6,5,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step370416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370417⟩, True.intro⟩, step370418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370420 : Forces 13 101 14 [1,3,0,9,0,6,5,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370421 : Forces 13 101 14 [1,3,13,9,0,6,5,0,7,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step370422 : Forces 13 101 14 [1,3,0,9,13,6,5,0,7,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step370423 : Forces 13 101 14 [1,3,0,9,0,6,5,13,7,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step291635 : Forces 13 101 13 [1,3,0,9,0,6,5,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step370420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370421⟩, True.intro⟩, step370422⟩, True.intro⟩, True.intro⟩, step370423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201276 : Forces 13 101 12 [1,3,0,9,0,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step291631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291632⟩, True.intro⟩, step291633⟩, True.intro⟩, True.intro⟩, step291634⟩, True.intro⟩, step291635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127019 : Forces 13 101 11 [1,3,0,9,0,6,5,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201276
  decide +kernel

theorem step69785 : Forces 13 101 10 [1,3,0,9,0,6,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127019
  decide +kernel

theorem step291636 : Forces 13 101 13 [1,3,0,0,9,6,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step291637 : Forces 13 101 13 [1,3,12,0,9,6,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step370424 : Forces 13 101 14 [1,3,0,12,9,6,5,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414845 : Forces 13 101 15 [1,3,13,12,9,6,5,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step414846 : Forces 13 101 15 [1,3,13,12,9,6,5,14,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step414847 : Forces 13 101 15 [1,3,13,12,9,6,5,0,7,14,8,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step370425 : Forces 13 101 14 [1,3,13,12,9,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step414845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414846⟩, True.intro⟩, step414847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370426 : Forces 13 101 14 [1,3,0,12,9,6,5,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step370427 : Forces 13 101 14 [1,3,0,12,9,6,5,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step291638 : Forces 13 101 13 [1,3,0,12,9,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step370424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370426⟩, True.intro⟩, step370427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370428 : Forces 13 101 14 [1,3,0,0,9,6,5,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370429 : Forces 13 101 14 [1,3,13,0,9,6,5,12,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370430 : Forces 13 101 14 [1,3,0,13,9,6,5,12,7,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step370431 : Forces 13 101 14 [1,3,0,0,9,6,5,12,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291639 : Forces 13 101 13 [1,3,0,0,9,6,5,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step370428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370429⟩, step370430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291640 : Forces 13 101 13 [1,3,0,0,9,6,5,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step201277 : Forces 13 101 12 [1,3,0,0,9,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step291636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291637⟩, step291638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291639⟩, True.intro⟩, step291640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127020 : Forces 13 101 11 [1,3,0,0,9,6,5,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201277
  decide +kernel

theorem step69786 : Forces 13 101 10 [1,3,0,0,9,6,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127020
  decide +kernel

theorem step291641 : Forces 13 101 13 [1,3,0,0,0,6,5,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step291642 : Forces 13 101 13 [1,3,12,0,0,6,5,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step370432 : Forces 13 101 14 [1,3,0,12,0,6,5,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370433 : Forces 13 101 14 [1,3,13,12,0,6,5,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370434 : Forces 13 101 14 [1,3,0,12,13,6,5,9,7,0,8,2] [] Required := by
  refine priced 9999 [(1333,p 0x64c524529024418820c2),(667,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step370435 : Forces 13 101 14 [1,3,0,12,0,6,5,9,7,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step291643 : Forces 13 101 13 [1,3,0,12,0,6,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step370432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370433⟩, True.intro⟩, step370434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291644 : Forces 13 101 13 [1,3,0,0,12,6,5,9,7,0,8,2] [] Required := by
  refine priced 9999 [(1333,p 0x19314914a40f24418820c2),(667,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step291645 : Forces 13 101 13 [1,3,0,0,0,6,5,9,7,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step201278 : Forces 13 101 12 [1,3,0,0,0,6,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step291641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291642⟩, step291643⟩, step291644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127021 : Forces 13 101 11 [1,3,0,0,0,6,5,9,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201278
  decide +kernel

theorem step69787 : Forces 13 101 10 [1,3,0,0,0,6,5,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127021
  decide +kernel

theorem step291646 : Forces 13 101 13 [1,3,0,0,0,6,5,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step291647 : Forces 13 101 13 [1,3,12,0,0,6,5,0,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step370436 : Forces 13 101 14 [1,3,0,12,0,6,5,0,7,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370437 : Forces 13 101 14 [1,3,13,12,0,6,5,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370438 : Forces 13 101 14 [1,3,0,12,13,6,5,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step370439 : Forces 13 101 14 [1,3,0,12,0,6,5,13,7,9,8,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step291648 : Forces 13 101 13 [1,3,0,12,0,6,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step370436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370437⟩, True.intro⟩, step370438⟩, True.intro⟩, True.intro⟩, step370439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370440 : Forces 13 101 14 [1,3,0,0,12,6,5,0,7,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step370441 : Forces 13 101 14 [1,3,13,0,12,6,5,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414848 : Forces 13 101 15 [1,3,0,13,12,6,5,0,7,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414849 : Forces 13 101 15 [1,3,14,13,12,6,5,0,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414850 : Forces 13 101 15 [1,3,0,13,12,6,5,14,7,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step370442 : Forces 13 101 14 [1,3,0,13,12,6,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step414848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370443 : Forces 13 101 14 [1,3,0,0,12,6,5,13,7,9,8,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step291649 : Forces 13 101 13 [1,3,0,0,12,6,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step370440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370441⟩, step370442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291650 : Forces 13 101 13 [1,3,0,0,0,6,5,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step201279 : Forces 13 101 12 [1,3,0,0,0,6,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step291646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291647⟩, step291648⟩, step291649⟩, True.intro⟩, True.intro⟩, step291650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127022 : Forces 13 101 11 [1,3,0,0,0,6,5,0,7,9,8,2] [] Required := by
  refine advance 5 7 ?_ step201279
  decide +kernel

theorem step69788 : Forces 13 101 10 [1,3,0,0,0,6,5,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127022
  decide +kernel

theorem step32615 : Forces 13 101 9 [1,3,0,0,0,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step69783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69784⟩, step69785⟩, step69786⟩, True.intro⟩, True.intro⟩, step69787⟩, True.intro⟩, step69788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14536 : Forces 13 101 8 [1,3,0,0,0,6,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32610⟩, step32611⟩, step32612⟩, True.intro⟩, True.intro⟩, step32613⟩, True.intro⟩, step32614⟩, step32615⟩, True.intro⟩
  decide +kernel

theorem step32616 : Forces 13 101 9 [1,3,0,0,0,6,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step32617 : Forces 13 101 9 [1,3,8,0,0,6,5,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step69789 : Forces 13 101 10 [1,3,0,8,0,6,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69790 : Forces 13 101 10 [1,3,9,8,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step127023 : Forces 13 101 11 [1,3,0,8,9,6,5,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127024 : Forces 13 101 11 [1,3,10,8,9,6,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step127025 : Forces 13 101 11 [1,3,0,8,9,6,5,10,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step127026 : Forces 13 101 11 [1,3,0,8,9,6,5,0,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step127027 : Forces 13 101 11 [1,3,0,8,9,6,5,0,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step69791 : Forces 13 101 10 [1,3,0,8,9,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step127023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127025⟩, step127026⟩, True.intro⟩, step127027⟩, True.intro⟩
  decide +kernel

theorem step127028 : Forces 13 101 11 [1,3,0,8,0,6,5,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127029 : Forces 13 101 11 [1,3,10,8,0,6,5,9,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step127030 : Forces 13 101 11 [1,3,0,8,10,6,5,9,0,7,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step127031 : Forces 13 101 11 [1,3,0,8,0,6,5,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step370444 : Forces 13 101 14 [1,3,0,8,0,6,5,9,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370445 : Forces 13 101 14 [1,3,13,8,0,6,5,9,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370446 : Forces 13 101 14 [1,3,0,8,13,6,5,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step370447 : Forces 13 101 14 [1,3,0,8,0,6,5,9,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step291651 : Forces 13 101 13 [1,3,0,8,0,6,5,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step370444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370445⟩, True.intro⟩, step370446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201280 : Forces 13 101 12 [1,3,0,8,0,6,5,9,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step291651
  decide +kernel

theorem step127032 : Forces 13 101 11 [1,3,0,8,0,6,5,9,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step201280
  decide +kernel

theorem step69792 : Forces 13 101 10 [1,3,0,8,0,6,5,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step127028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127029⟩, True.intro⟩, step127030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127031⟩, True.intro⟩, step127032⟩, True.intro⟩
  decide +kernel

theorem step69793 : Forces 13 101 10 [1,3,0,8,0,6,5,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69794 : Forces 13 101 10 [1,3,0,8,0,6,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32618 : Forces 13 101 9 [1,3,0,8,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69790⟩, True.intro⟩, step69791⟩, True.intro⟩, True.intro⟩, step69792⟩, step69793⟩, True.intro⟩, step69794⟩, True.intro⟩
  decide +kernel

theorem step69795 : Forces 13 101 10 [1,3,0,0,8,6,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step69796 : Forces 13 101 10 [1,3,9,0,8,6,5,0,0,7,0,2] [] Required := by
  refine priced 9999 [(714,p 0x3262d4655290712830841478c41852082902),(357,p 0xc98b51544841c2908),(1429,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step127033 : Forces 13 101 11 [1,3,0,9,8,6,5,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127034 : Forces 13 101 11 [1,3,10,9,8,6,5,0,0,7,0,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step127035 : Forces 13 101 11 [1,3,0,9,8,6,5,10,0,7,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step127036 : Forces 13 101 11 [1,3,0,9,8,6,5,0,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step127037 : Forces 13 101 11 [1,3,0,9,8,6,5,0,0,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step69797 : Forces 13 101 10 [1,3,0,9,8,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step127033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127035⟩, step127036⟩, True.intro⟩, step127037⟩, True.intro⟩
  decide +kernel

theorem step69798 : Forces 13 101 10 [1,3,0,0,8,6,5,9,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step127038 : Forces 13 101 11 [1,3,0,0,8,6,5,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step127039 : Forces 13 101 11 [1,3,10,0,8,6,5,0,9,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step291652 : Forces 13 101 13 [1,3,0,10,8,6,5,0,9,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step291653 : Forces 13 101 13 [1,3,12,10,8,6,5,0,9,7,0,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step291654 : Forces 13 101 13 [1,3,0,10,8,6,5,12,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step291655 : Forces 13 101 13 [1,3,0,10,8,6,5,0,9,7,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step201281 : Forces 13 101 12 [1,3,0,10,8,6,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step291652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291654⟩, True.intro⟩, True.intro⟩, step291655⟩, True.intro⟩
  decide +kernel

theorem step127040 : Forces 13 101 11 [1,3,0,10,8,6,5,0,9,7,0,2] [] Required := by
  refine advance 5 7 ?_ step201281
  decide +kernel

theorem step127041 : Forces 13 101 11 [1,3,0,0,8,6,5,10,9,7,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step127042 : Forces 13 101 11 [1,3,0,0,8,6,5,0,9,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step69799 : Forces 13 101 10 [1,3,0,0,8,6,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step127038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127039⟩, step127040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127041⟩, True.intro⟩, True.intro⟩, step127042⟩, True.intro⟩
  decide +kernel

theorem step69800 : Forces 13 101 10 [1,3,0,0,8,6,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32619 : Forces 13 101 9 [1,3,0,0,8,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69796⟩, step69797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69798⟩, step69799⟩, True.intro⟩, step69800⟩, True.intro⟩
  decide +kernel

theorem step69801 : Forces 13 101 10 [1,3,0,0,0,6,5,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69802 : Forces 13 101 10 [1,3,9,0,0,6,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step127043 : Forces 13 101 11 [1,3,0,9,0,6,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127044 : Forces 13 101 11 [1,3,10,9,0,6,5,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step127045 : Forces 13 101 11 [1,3,0,9,10,6,5,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step127046 : Forces 13 101 11 [1,3,0,9,0,6,5,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127047 : Forces 13 101 11 [1,3,0,9,0,6,5,8,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69803 : Forces 13 101 10 [1,3,0,9,0,6,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step127043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127044⟩, True.intro⟩, step127045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127046⟩, True.intro⟩, step127047⟩, True.intro⟩
  decide +kernel

theorem step69804 : Forces 13 101 10 [1,3,0,0,9,6,5,8,0,7,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0624e292614929344718838c2),(588,p 0xc98b515252812938d1c318818c2),(294,p 0x64c5a8a92940d1c318818c2),(883,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step69805 : Forces 13 101 10 [1,3,0,0,0,6,5,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69806 : Forces 13 101 10 [1,3,0,0,0,6,5,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32620 : Forces 13 101 9 [1,3,0,0,0,6,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step69801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69802⟩, step69803⟩, step69804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69805⟩, True.intro⟩, step69806⟩, True.intro⟩
  decide +kernel

theorem step69807 : Forces 13 101 10 [1,3,0,0,0,6,5,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127048 : Forces 13 101 11 [1,3,9,0,0,6,5,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step127049 : Forces 13 101 11 [1,3,9,10,0,6,5,0,8,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0x19316a18b49529071483111ca40c51852882942),(92,p 0x3262d431692a520e25061e3148),(1297,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step127050 : Forces 13 101 11 [1,3,9,0,10,6,5,0,8,7,0,2] [] Required := by
  refine priced 10007 [(455,p 0x19316a18b499310714830a41478e41872083902),(2727,p 0x18b5884202108)] ?_
  decide +kernel

theorem step127051 : Forces 13 101 11 [1,3,9,0,0,6,5,10,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step127052 : Forces 13 101 11 [1,3,9,0,0,6,5,0,8,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69808 : Forces 13 101 10 [1,3,9,0,0,6,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step127048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127049⟩, step127050⟩, True.intro⟩, True.intro⟩, step127051⟩, True.intro⟩, True.intro⟩, step127052⟩, True.intro⟩
  decide +kernel

theorem step69809 : Forces 13 101 10 [1,3,0,9,0,6,5,0,8,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69810 : Forces 13 101 10 [1,3,0,0,9,6,5,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step69811 : Forces 13 101 10 [1,3,0,0,0,6,5,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69812 : Forces 13 101 10 [1,3,0,0,0,6,5,0,8,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32621 : Forces 13 101 9 [1,3,0,0,0,6,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step69807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69808⟩, step69809⟩, step69810⟩, True.intro⟩, True.intro⟩, step69811⟩, True.intro⟩, True.intro⟩, step69812⟩, True.intro⟩
  decide +kernel

theorem step69813 : Forces 13 101 10 [1,3,0,0,0,6,5,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step69814 : Forces 13 101 10 [1,3,9,0,0,6,5,0,0,7,8,2] [] Required := by
  refine priced 10002 [(1053,p 0xca64a0e21061e68841842082102),(526,p 0xaa2420e21061e48841842082102),(702,p 0x55121071e2108),(351,p 0x55121071a2108),(175,p 0x4d121071a2108),(351,p 0x1344841c2108)] ?_
  decide +kernel

theorem step291656 : Forces 13 101 13 [1,3,0,9,0,6,5,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step291657 : Forces 13 101 13 [1,3,12,9,0,6,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370448 : Forces 13 101 14 [1,3,0,9,12,6,5,0,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step370449 : Forces 13 101 14 [1,3,13,9,12,6,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370450 : Forces 13 101 14 [1,3,0,9,12,6,5,13,0,7,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414851 : Forces 13 101 15 [1,3,0,9,12,6,5,0,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414852 : Forces 13 101 15 [1,3,14,9,12,6,5,0,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414853 : Forces 13 101 15 [1,3,0,9,12,6,5,14,13,7,8,2] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step370451 : Forces 13 101 14 [1,3,0,9,12,6,5,0,13,7,8,2] [] Required := by
  refine splitGap ?_ step414851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291658 : Forces 13 101 13 [1,3,0,9,12,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step370448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370450⟩, step370451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291659 : Forces 13 101 13 [1,3,0,9,0,6,5,12,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step370452 : Forces 13 101 14 [1,3,0,9,0,6,5,0,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370453 : Forces 13 101 14 [1,3,13,9,0,6,5,0,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370454 : Forces 13 101 14 [1,3,0,9,13,6,5,0,12,7,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step414854 : Forces 13 101 15 [1,3,0,9,0,6,5,13,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414855 : Forces 13 101 15 [1,3,14,9,0,6,5,13,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414856 : Forces 13 101 15 [1,3,0,9,14,6,5,13,12,7,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step370455 : Forces 13 101 14 [1,3,0,9,0,6,5,13,12,7,8,2] [] Required := by
  refine splitGap ?_ step414854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414855⟩, True.intro⟩, step414856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291660 : Forces 13 101 13 [1,3,0,9,0,6,5,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step370452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370453⟩, True.intro⟩, step370454⟩, True.intro⟩, True.intro⟩, step370455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201282 : Forces 13 101 12 [1,3,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step291656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291657⟩, True.intro⟩, step291658⟩, True.intro⟩, True.intro⟩, step291659⟩, step291660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127053 : Forces 13 101 11 [1,3,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step201282
  decide +kernel

theorem step69815 : Forces 13 101 10 [1,3,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127053
  decide +kernel

theorem step69816 : Forces 13 101 10 [1,3,0,0,9,6,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step291661 : Forces 13 101 13 [1,3,0,0,0,6,5,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step291662 : Forces 13 101 13 [1,3,12,0,0,6,5,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370456 : Forces 13 101 14 [1,3,0,12,0,6,5,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370457 : Forces 13 101 14 [1,3,13,12,0,6,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370458 : Forces 13 101 14 [1,3,0,12,13,6,5,9,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step370459 : Forces 13 101 14 [1,3,0,12,0,6,5,9,13,7,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step291663 : Forces 13 101 13 [1,3,0,12,0,6,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step370456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370457⟩, True.intro⟩, step370458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291664 : Forces 13 101 13 [1,3,0,0,12,6,5,9,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step291665 : Forces 13 101 13 [1,3,0,0,0,6,5,9,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step201283 : Forces 13 101 12 [1,3,0,0,0,6,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step291661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291662⟩, step291663⟩, step291664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127054 : Forces 13 101 11 [1,3,0,0,0,6,5,9,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step201283
  decide +kernel

theorem step69817 : Forces 13 101 10 [1,3,0,0,0,6,5,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127054
  decide +kernel

theorem step291666 : Forces 13 101 13 [1,3,0,0,0,6,5,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step291667 : Forces 13 101 13 [1,3,12,0,0,6,5,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370460 : Forces 13 101 14 [1,3,0,12,0,6,5,0,9,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370461 : Forces 13 101 14 [1,3,13,12,0,6,5,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370462 : Forces 13 101 14 [1,3,0,12,13,6,5,0,9,7,8,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step370463 : Forces 13 101 14 [1,3,0,12,0,6,5,13,9,7,8,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step291668 : Forces 13 101 13 [1,3,0,12,0,6,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step370460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370461⟩, True.intro⟩, step370462⟩, True.intro⟩, True.intro⟩, step370463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370464 : Forces 13 101 14 [1,3,0,0,12,6,5,0,9,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step370465 : Forces 13 101 14 [1,3,13,0,12,6,5,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414857 : Forces 13 101 15 [1,3,0,13,12,6,5,0,9,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414858 : Forces 13 101 15 [1,3,14,13,12,6,5,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414859 : Forces 13 101 15 [1,3,0,13,12,6,5,14,9,7,8,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step370466 : Forces 13 101 14 [1,3,0,13,12,6,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step414857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370467 : Forces 13 101 14 [1,3,0,0,12,6,5,13,9,7,8,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step291669 : Forces 13 101 13 [1,3,0,0,12,6,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step370464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370465⟩, step370466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291670 : Forces 13 101 13 [1,3,0,0,0,6,5,12,9,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201284 : Forces 13 101 12 [1,3,0,0,0,6,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step291666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291667⟩, step291668⟩, step291669⟩, True.intro⟩, True.intro⟩, step291670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127055 : Forces 13 101 11 [1,3,0,0,0,6,5,0,9,7,8,2] [] Required := by
  refine advance 5 7 ?_ step201284
  decide +kernel

theorem step69818 : Forces 13 101 10 [1,3,0,0,0,6,5,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127055
  decide +kernel

theorem step32622 : Forces 13 101 9 [1,3,0,0,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step69813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69814⟩, step69815⟩, step69816⟩, True.intro⟩, True.intro⟩, step69817⟩, step69818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14537 : Forces 13 101 8 [1,3,0,0,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32617⟩, step32618⟩, step32619⟩, True.intro⟩, True.intro⟩, step32620⟩, step32621⟩, True.intro⟩, step32622⟩, True.intro⟩
  decide +kernel

end Pure13L101
