import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5749 : Forces 14 118 9 [1,2,0,7,0,0,0,0,6,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step5750 : Forces 14 118 9 [1,2,8,7,0,0,0,0,6,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54d11ca40c51852882942),(2,p 0x1b6ca524aa689e3148),(2,p 0x1b294a2689e314a)] ?_
  decide +kernel

theorem step5751 : Forces 14 118 9 [1,2,0,7,8,0,0,0,6,0,0,5,4] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d54c8314398834518828c2),(217,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step23185 : Forces 14 118 11 [1,2,0,7,0,8,0,0,6,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step23186 : Forces 14 118 11 [1,2,10,7,0,8,0,0,6,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step23187 : Forces 14 118 11 [1,2,0,7,10,8,0,0,6,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step43710 : Forces 14 118 12 [1,2,0,7,0,8,10,0,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43711 : Forces 14 118 12 [1,2,11,7,0,8,10,0,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step43712 : Forces 14 118 12 [1,2,0,7,11,8,10,0,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step43713 : Forces 14 118 12 [1,2,0,7,0,8,10,11,6,0,0,5,4] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step43714 : Forces 14 118 12 [1,2,0,7,0,8,10,0,6,11,0,5,4] [] Required := by
  refine priced 10003 [(233,p 0x366ad435692e520e290622394834618830c2),(232,p 0x366ad435692e520e250622394834518828c2),(233,p 0x366ad435692a520e25061e39482c518828c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step82740 : Forces 14 118 13 [1,2,0,7,0,8,10,0,6,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82741 : Forces 14 118 13 [1,2,12,7,0,8,10,0,6,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step82742 : Forces 14 118 13 [1,2,0,7,12,8,10,0,6,0,11,5,4] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step82743 : Forces 14 118 13 [1,2,0,7,0,8,10,12,6,0,11,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step82744 : Forces 14 118 13 [1,2,0,7,0,8,10,0,6,12,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step43715 : Forces 14 118 12 [1,2,0,7,0,8,10,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step82740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82741⟩, True.intro⟩, step82742⟩, True.intro⟩, True.intro⟩, step82743⟩, True.intro⟩, step82744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23188 : Forces 14 118 11 [1,2,0,7,0,8,10,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43711⟩, True.intro⟩, step43712⟩, True.intro⟩, True.intro⟩, step43713⟩, True.intro⟩, step43714⟩, step43715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43716 : Forces 14 118 12 [1,2,0,7,0,8,0,10,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43717 : Forces 14 118 12 [1,2,11,7,0,8,0,10,6,0,0,5,4] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa48b520a9473111ca40c51862883142),(953,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step43718 : Forces 14 118 12 [1,2,0,7,11,8,0,10,6,0,0,5,4] [] Required := by
  refine priced 10002 [(426,p 0x36d9aa48d520a92730939441c834618830c2),(283,p 0x36d9aa48b520a92730839439c82c518828c2),(142,p 0x1b6cb52452904c939841ca2c518828c2),(355,p 0x6ca52841ce1c318818c2)] ?_
  decide +kernel

theorem step43719 : Forces 14 118 12 [1,2,0,7,0,8,11,10,6,0,0,5,4] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step43720 : Forces 14 118 12 [1,2,0,7,0,8,0,10,6,11,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b41524e622394834518828c2),(527,p 0x1b356a1ab49524e61e31482c518828c2)] ?_
  decide +kernel

theorem step43721 : Forces 14 118 12 [1,2,0,7,0,8,0,10,6,0,11,5,4] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step23189 : Forces 14 118 11 [1,2,0,7,0,8,0,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43717⟩, True.intro⟩, step43718⟩, True.intro⟩, step43719⟩, True.intro⟩, True.intro⟩, step43720⟩, step43721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23190 : Forces 14 118 11 [1,2,0,7,0,8,0,0,6,10,0,5,4] [] Required := by
  refine priced 10005 [(233,p 0x6cd5a86ad265528e626394834618828c2),(232,p 0x6cd5a86ad255524e62231482c518828c2),(349,p 0x6cd5a86ad255524e61e31482c518828c2),(233,p 0x6cd5a86ad255524e61e31482c518820c2),(116,p 0x16b5933c7398314a1c318818c2),(232,p 0x739c294a)] ?_
  decide +kernel

theorem step43722 : Forces 14 118 12 [1,2,0,7,0,8,0,0,6,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43723 : Forces 14 118 12 [1,2,11,7,0,8,0,0,6,0,10,5,4] [] Required := by
  refine priced 4 [(1,p 0x2e52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step43724 : Forces 14 118 12 [1,2,0,7,11,8,0,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step43725 : Forces 14 118 12 [1,2,0,7,0,8,11,0,6,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82745 : Forces 14 118 13 [1,2,0,7,0,8,0,11,6,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82746 : Forces 14 118 13 [1,2,12,7,0,8,0,11,6,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step82747 : Forces 14 118 13 [1,2,0,7,12,8,0,11,6,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step130866 : Forces 14 118 14 [1,2,0,7,0,8,12,11,6,0,10,5,4] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130867 : Forces 14 118 14 [1,2,13,7,0,8,12,11,6,0,10,5,4] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step130868 : Forces 14 118 14 [1,2,0,7,13,8,12,11,6,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step130869 : Forces 14 118 14 [1,2,0,7,0,8,12,11,6,13,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step82748 : Forces 14 118 13 [1,2,0,7,0,8,12,11,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step130866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130867⟩, True.intro⟩, step130868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82749 : Forces 14 118 13 [1,2,0,7,0,8,0,11,6,12,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43726 : Forces 14 118 12 [1,2,0,7,0,8,0,11,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step82745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82746⟩, True.intro⟩, step82747⟩, True.intro⟩, step82748⟩, True.intro⟩, True.intro⟩, step82749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43727 : Forces 14 118 12 [1,2,0,7,0,8,0,0,6,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23191 : Forces 14 118 11 [1,2,0,7,0,8,0,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step43722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43723⟩, True.intro⟩, step43724⟩, True.intro⟩, step43725⟩, step43726⟩, True.intro⟩, step43727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12462 : Forces 14 118 10 [1,2,0,7,0,8,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step23185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23186⟩, True.intro⟩, step23187⟩, True.intro⟩, step23188⟩, step23189⟩, True.intro⟩, step23190⟩, step23191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5752 : Forces 14 118 9 [1,2,0,7,0,8,0,0,6,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12462
  decide +kernel

theorem step5753 : Forces 14 118 9 [1,2,0,7,0,0,8,0,6,0,0,5,4] [] Required := by
  refine priced 33 [(3,p 0xdb66a9254a41c9a239482c518828c2),(1,p 0xdae52924c941c89a294824418820c2),(1,p 0x16b588420318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23192 : Forces 14 118 11 [1,2,0,7,0,0,0,8,6,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step23193 : Forces 14 118 11 [1,2,10,7,0,0,0,8,6,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db354916a4154d11ca40c51852882942),(2,p 0xdb6529229482689e3148),(2,p 0x6ca52889e314a)] ?_
  decide +kernel

theorem step23194 : Forces 14 118 11 [1,2,0,7,10,0,0,8,6,0,0,5,4] [] Required := by
  refine priced 9999 [(417,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db314916a4154c831439882c518828c2),(417,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step43728 : Forces 14 118 12 [1,2,0,7,0,10,0,8,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43729 : Forces 14 118 12 [1,2,11,7,0,10,0,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step43730 : Forces 14 118 12 [1,2,0,7,11,10,0,8,6,0,0,5,4] [] Required := by
  refine priced 10002 [(426,p 0x36d9aa48d520a92730939441c834618830c2),(283,p 0x36d9aa48b520a92730839439c82c518828c2),(142,p 0x1b6cb52452904c939841ca2c518828c2),(355,p 0x6ca52841ce1c318818c2)] ?_
  decide +kernel

theorem step43731 : Forces 14 118 12 [1,2,0,7,0,10,11,8,6,0,0,5,4] [] Required := by
  refine priced 42 [(2,p 0x36d9aa48d5205a8e294626414834618830c2),(3,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step43732 : Forces 14 118 12 [1,2,0,7,0,10,0,8,6,11,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b41524e622394834518828c2),(527,p 0x1b356a1ab49524e61e31482c518828c2)] ?_
  decide +kernel

theorem step82750 : Forces 14 118 13 [1,2,0,7,0,10,0,8,6,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82751 : Forces 14 118 13 [1,2,12,7,0,10,0,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step82752 : Forces 14 118 13 [1,2,0,7,12,10,0,8,6,0,11,5,4] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48d520a92730939441c834618830c2),(333,p 0x1929492641cc24418820c2),(333,p 0x39ce)] ?_
  decide +kernel

theorem step82753 : Forces 14 118 13 [1,2,0,7,0,10,12,8,6,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82754 : Forces 14 118 13 [1,2,0,7,0,10,0,8,6,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43733 : Forces 14 118 12 [1,2,0,7,0,10,0,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step82750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82751⟩, True.intro⟩, step82752⟩, True.intro⟩, step82753⟩, True.intro⟩, True.intro⟩, step82754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23195 : Forces 14 118 11 [1,2,0,7,0,10,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43729⟩, True.intro⟩, step43730⟩, True.intro⟩, step43731⟩, True.intro⟩, True.intro⟩, step43732⟩, step43733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23196 : Forces 14 118 11 [1,2,0,7,0,0,10,8,6,0,0,5,4] [] Required := by
  refine priced 10000 [(78,p 0x6db354918a40a51c9a6414834618830c2),(697,p 0x6db354916a40a51c9a239482c518828c2),(465,p 0x1b5ca52489a314824418820c2),(310,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23197 : Forces 14 118 11 [1,2,0,7,0,0,0,8,6,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682a9a2394834518828c2),(527,p 0x366ad435692a99e31482c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step43734 : Forces 14 118 12 [1,2,0,7,0,0,0,8,6,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step43735 : Forces 14 118 12 [1,2,11,7,0,0,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step43736 : Forces 14 118 12 [1,2,0,7,11,0,0,8,6,0,10,5,4] [] Required := by
  refine priced 10003 [(463,p 0x1b35491aa4154c9314418834618830c2),(278,p 0x1b354918a4154c831439882c518828c2),(648,p 0x294a22318c1c318818c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step82755 : Forces 14 118 13 [1,2,0,7,0,11,0,8,6,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82756 : Forces 14 118 13 [1,2,12,7,0,11,0,8,6,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step82757 : Forces 14 118 13 [1,2,0,7,12,11,0,8,6,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step130870 : Forces 14 118 14 [1,2,0,7,0,11,12,8,6,0,10,5,4] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130871 : Forces 14 118 14 [1,2,13,7,0,11,12,8,6,0,10,5,4] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step130872 : Forces 14 118 14 [1,2,0,7,13,11,12,8,6,0,10,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130873 : Forces 14 118 14 [1,2,0,7,0,11,12,8,6,13,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step82758 : Forces 14 118 13 [1,2,0,7,0,11,12,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step130870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130871⟩, True.intro⟩, step130872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82759 : Forces 14 118 13 [1,2,0,7,0,11,0,8,6,12,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43737 : Forces 14 118 12 [1,2,0,7,0,11,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step82755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82756⟩, True.intro⟩, step82757⟩, True.intro⟩, step82758⟩, True.intro⟩, True.intro⟩, step82759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43738 : Forces 14 118 12 [1,2,0,7,0,0,11,8,6,0,10,5,4] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step43739 : Forces 14 118 12 [1,2,0,7,0,0,0,8,6,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step23198 : Forces 14 118 11 [1,2,0,7,0,0,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step43734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43735⟩, True.intro⟩, step43736⟩, step43737⟩, step43738⟩, True.intro⟩, True.intro⟩, step43739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12463 : Forces 14 118 10 [1,2,0,7,0,0,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step23192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23193⟩, True.intro⟩, step23194⟩, step23195⟩, step23196⟩, True.intro⟩, True.intro⟩, step23197⟩, step23198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5754 : Forces 14 118 9 [1,2,0,7,0,0,0,8,6,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12463
  decide +kernel

theorem step5755 : Forces 14 118 9 [1,2,0,7,0,0,0,0,6,8,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa9a2394834518828c2),(1,p 0x6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

theorem step5756 : Forces 14 118 9 [1,2,0,7,0,0,0,0,6,0,8,5,4] [] Required := by
  refine priced 9997 [(714,p 0x6cd524ba69a239482c518828c2),(238,p 0x6cd524aa699e39482c518828c2),(238,p 0x5ca5249a679a294824418820c2),(715,p 0x89e318c),(238,p 0x8420318c)] ?_
  decide +kernel

theorem step2433 : Forces 14 118 8 [1,2,0,7,0,0,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step5749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5750⟩, True.intro⟩, step5751⟩, step5752⟩, step5753⟩, step5754⟩, True.intro⟩, step5755⟩, step5756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5757 : Forces 14 118 9 [1,2,0,0,7,0,0,0,6,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step5758 : Forces 14 118 9 [1,2,8,0,7,0,0,0,6,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xdb66a9255344731468a41852082902),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step5759 : Forces 14 118 9 [1,2,0,8,7,0,0,0,6,0,0,5,4] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d54c8314398834518828c2),(217,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step5760 : Forces 14 118 9 [1,2,0,0,7,8,0,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(190,p 0xdb66a9265524e612728f34618830c2),(381,p 0xdb66a925d524e612728f34618830c2),(191,p 0xdb66a925d524e612728f2c518828c2),(190,p 0xdae52924d11ce60e728b1c318818c2),(286,p 0x6d729492688e73091c318818c2),(286,p 0x5ad6)] ?_
  decide +kernel

theorem step5761 : Forces 14 118 9 [1,2,0,0,7,0,8,0,6,0,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0xdb66a9254a41c990628f2c518828c2),(834,p 0xdaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5762 : Forces 14 118 9 [1,2,0,0,7,0,0,8,6,0,0,5,4] [] Required := by
  refine priced 10003 [(322,p 0xdb66a9231482a992628f34618830c2),(117,p 0xdb66a9231482a992628f2c518828c2),(263,p 0xdb66a922d482a992628f2c518828c2),(117,p 0xdb66a922d482a992628d2c518828c2),(409,p 0x1b294a2268c628b1c318818c2),(146,p 0x5ca52888c63091c318818c2)] ?_
  decide +kernel

theorem step5763 : Forces 14 118 9 [1,2,0,0,7,0,0,0,6,8,0,5,4] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa990628f34518828c2),(217,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step5764 : Forces 14 118 9 [1,2,0,0,7,0,0,0,6,0,8,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd524ba6990628f2c518828c2),(417,p 0x5ca5249a278c628b1c318818c2),(417,p 0xa5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2434 : Forces 14 118 8 [1,2,0,0,7,0,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step5757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5758⟩, step5759⟩, True.intro⟩, step5760⟩, step5761⟩, step5762⟩, True.intro⟩, step5763⟩, step5764⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
