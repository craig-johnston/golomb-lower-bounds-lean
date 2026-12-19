import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28616 : Forces 14 118 11 [1,3,0,0,0,8,5,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28617 : Forces 14 118 11 [1,3,10,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step52776 : Forces 14 118 12 [1,3,0,10,0,8,5,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52777 : Forces 14 118 12 [1,3,11,10,0,8,5,0,6,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step52778 : Forces 14 118 12 [1,3,0,10,11,8,5,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa49b2d071483094144a083c718838c2),(571,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step52779 : Forces 14 118 12 [1,3,0,10,0,8,5,11,6,0,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb5245290294722394824418820c2),(417,p 0xdb6529229481e314824418820c2),(417,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step52780 : Forces 14 118 12 [1,3,0,10,0,8,5,0,6,11,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad435692a520e29062239482c518828c2),(577,p 0x366ad435692a520e25061e39482c518828c2),(192,p 0x366ad42d692a520e25061e314824418820c2)] ?_
  decide +kernel

theorem step92105 : Forces 14 118 13 [1,3,0,10,0,8,5,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92106 : Forces 14 118 13 [1,3,12,10,0,8,5,0,6,0,11,7,2] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step92107 : Forces 14 118 13 [1,3,0,10,12,8,5,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step92108 : Forces 14 118 13 [1,3,0,10,0,8,5,12,6,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step92109 : Forces 14 118 13 [1,3,0,10,0,8,5,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52781 : Forces 14 118 12 [1,3,0,10,0,8,5,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step92105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92106⟩, True.intro⟩, step92107⟩, True.intro⟩, True.intro⟩, step92108⟩, True.intro⟩, step92109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28618 : Forces 14 118 11 [1,3,0,10,0,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step52776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52777⟩, True.intro⟩, step52778⟩, True.intro⟩, True.intro⟩, step52779⟩, True.intro⟩, step52780⟩, step52781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52782 : Forces 14 118 12 [1,3,0,0,10,8,5,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step92110 : Forces 14 118 13 [1,3,11,0,10,8,5,0,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step92111 : Forces 14 118 13 [1,3,11,12,10,8,5,0,6,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step92112 : Forces 14 118 13 [1,3,11,0,10,8,5,12,6,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step92113 : Forces 14 118 13 [1,3,11,0,10,8,5,0,6,12,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step92114 : Forces 14 118 13 [1,3,11,0,10,8,5,0,6,0,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step52783 : Forces 14 118 12 [1,3,11,0,10,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step92110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92112⟩, True.intro⟩, step92113⟩, step92114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52784 : Forces 14 118 12 [1,3,0,11,10,8,5,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa49b2d071483094144a083c718838c2),(571,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step52785 : Forces 14 118 12 [1,3,0,0,10,8,5,11,6,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step92115 : Forces 14 118 13 [1,3,0,0,10,8,5,0,6,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92116 : Forces 14 118 13 [1,3,12,0,10,8,5,0,6,11,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step92117 : Forces 14 118 13 [1,3,0,12,10,8,5,0,6,11,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step92118 : Forces 14 118 13 [1,3,0,0,10,8,5,12,6,11,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92119 : Forces 14 118 13 [1,3,0,0,10,8,5,0,6,11,12,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step52786 : Forces 14 118 12 [1,3,0,0,10,8,5,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step92115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92116⟩, step92117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92118⟩, True.intro⟩, True.intro⟩, step92119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52787 : Forces 14 118 12 [1,3,0,0,10,8,5,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step28619 : Forces 14 118 11 [1,3,0,0,10,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step52782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52783⟩, step52784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52785⟩, True.intro⟩, step52786⟩, step52787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28620 : Forces 14 118 11 [1,3,0,0,0,8,5,10,6,0,0,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step52788 : Forces 14 118 12 [1,3,0,0,0,8,5,0,6,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step52789 : Forces 14 118 12 [1,3,11,0,0,8,5,0,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step52790 : Forces 14 118 12 [1,3,0,11,0,8,5,0,6,10,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad435692a520e29062239482c518828c2),(577,p 0x366ad435692a520e25061e39482c518828c2),(192,p 0x366ad42d692a520e25061e314824418820c2)] ?_
  decide +kernel

theorem step92120 : Forces 14 118 13 [1,3,0,0,11,8,5,0,6,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92121 : Forces 14 118 13 [1,3,12,0,11,8,5,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step92122 : Forces 14 118 13 [1,3,0,12,11,8,5,0,6,10,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step92123 : Forces 14 118 13 [1,3,0,0,11,8,5,12,6,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step92124 : Forces 14 118 13 [1,3,0,0,11,8,5,0,6,10,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step52791 : Forces 14 118 12 [1,3,0,0,11,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step92120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92121⟩, step92122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92123⟩, True.intro⟩, True.intro⟩, step92124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52792 : Forces 14 118 12 [1,3,0,0,0,8,5,11,6,10,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step52793 : Forces 14 118 12 [1,3,0,0,0,8,5,0,6,10,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28621 : Forces 14 118 11 [1,3,0,0,0,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step52788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52789⟩, step52790⟩, step52791⟩, True.intro⟩, True.intro⟩, step52792⟩, True.intro⟩, True.intro⟩, step52793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52794 : Forces 14 118 12 [1,3,0,0,0,8,5,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step52795 : Forces 14 118 12 [1,3,11,0,0,8,5,0,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step92125 : Forces 14 118 13 [1,3,0,11,0,8,5,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92126 : Forces 14 118 13 [1,3,12,11,0,8,5,0,6,0,10,7,2] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step162212 : Forces 14 118 15 [1,3,0,11,12,8,5,0,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162213 : Forces 14 118 15 [1,3,14,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162214 : Forces 14 118 15 [1,3,0,11,12,8,5,14,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162215 : Forces 14 118 15 [1,3,0,11,12,8,5,0,6,14,10,7,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step135613 : Forces 14 118 14 [1,3,0,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162214⟩, True.intro⟩, step162215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92127 : Forces 14 118 13 [1,3,0,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step135613
  decide +kernel

theorem step92128 : Forces 14 118 13 [1,3,0,11,0,8,5,12,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step92129 : Forces 14 118 13 [1,3,0,11,0,8,5,0,6,12,10,7,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52796 : Forces 14 118 12 [1,3,0,11,0,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step92125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92126⟩, True.intro⟩, step92127⟩, True.intro⟩, True.intro⟩, step92128⟩, True.intro⟩, step92129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52797 : Forces 14 118 12 [1,3,0,0,11,8,5,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step52798 : Forces 14 118 12 [1,3,0,0,0,8,5,11,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step52799 : Forces 14 118 12 [1,3,0,0,0,8,5,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28622 : Forces 14 118 11 [1,3,0,0,0,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step52794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52795⟩, step52796⟩, step52797⟩, True.intro⟩, True.intro⟩, step52798⟩, True.intro⟩, step52799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15235 : Forces 14 118 10 [1,3,0,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step28616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28617⟩, step28618⟩, step28619⟩, True.intro⟩, True.intro⟩, step28620⟩, True.intro⟩, step28621⟩, step28622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7367 : Forces 14 118 9 [1,3,0,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15235
  decide +kernel

theorem step7368 : Forces 14 118 9 [1,3,0,0,0,0,5,8,6,0,0,7,2] [] Required := by
  refine priced 9999 [(256,p 0xdb66a922d4816a3934cf2c518828c2),(513,p 0xdb66a922d4814a3934cf2c518828c2),(128,p 0x6d7294914a4133cb24418820c2),(257,p 0x36a94a49134b24418820c2),(256,p 0xd94a50f2c91c318818c2),(128,p 0x2108)] ?_
  decide +kernel

theorem step7369 : Forces 14 118 9 [1,3,0,0,0,0,5,0,6,8,0,7,2] [] Required := by
  refine priced 9997 [(345,p 0xd9ab50d5a4b94839544f2c518828c2),(517,p 0xd9ab50d5a4a94839344f2c518828c2),(172,p 0xd9ab50d5a4a9483933cd2c418820c2),(173,p 0x2d6b10840f2c91c318818c2),(172,p 0x2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step28623 : Forces 14 118 11 [1,3,0,0,0,0,5,0,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step28624 : Forces 14 118 11 [1,3,10,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e58841842082102),(1,p 0xa94a49321071e5922106),(1,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step52800 : Forces 14 118 12 [1,3,0,10,0,0,5,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52801 : Forces 14 118 12 [1,3,11,10,0,0,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92130 : Forces 14 118 13 [1,3,0,10,11,0,5,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92131 : Forces 14 118 13 [1,3,12,10,11,0,5,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92132 : Forces 14 118 13 [1,3,0,10,11,12,5,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92133 : Forces 14 118 13 [1,3,0,10,11,0,5,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92134 : Forces 14 118 13 [1,3,0,10,11,0,5,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52802 : Forces 14 118 12 [1,3,0,10,11,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step92130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92131⟩, True.intro⟩, True.intro⟩, step92132⟩, True.intro⟩, step92133⟩, True.intro⟩, step92134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92135 : Forces 14 118 13 [1,3,0,10,0,11,5,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92136 : Forces 14 118 13 [1,3,12,10,0,11,5,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135614 : Forces 14 118 14 [1,3,0,10,12,11,5,0,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135615 : Forces 14 118 14 [1,3,13,10,12,11,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162216 : Forces 14 118 15 [1,3,0,10,12,11,5,13,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162217 : Forces 14 118 15 [1,3,14,10,12,11,5,13,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162218 : Forces 14 118 15 [1,3,0,10,12,11,5,13,6,14,8,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step135616 : Forces 14 118 14 [1,3,0,10,12,11,5,13,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135617 : Forces 14 118 14 [1,3,0,10,12,11,5,0,6,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step92137 : Forces 14 118 13 [1,3,0,10,12,11,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step135614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135616⟩, True.intro⟩, step135617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92138 : Forces 14 118 13 [1,3,0,10,0,11,5,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92139 : Forces 14 118 13 [1,3,0,10,0,11,5,0,6,12,8,7,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52803 : Forces 14 118 12 [1,3,0,10,0,11,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step92135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92136⟩, True.intro⟩, step92137⟩, True.intro⟩, True.intro⟩, step92138⟩, True.intro⟩, step92139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52804 : Forces 14 118 12 [1,3,0,10,0,0,5,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step52805 : Forces 14 118 12 [1,3,0,10,0,0,5,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step28625 : Forces 14 118 11 [1,3,0,10,0,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step52800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52801⟩, True.intro⟩, step52802⟩, step52803⟩, True.intro⟩, step52804⟩, True.intro⟩, step52805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52806 : Forces 14 118 12 [1,3,0,0,10,0,5,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52807 : Forces 14 118 12 [1,3,11,0,10,0,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92140 : Forces 14 118 13 [1,3,0,11,10,0,5,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92141 : Forces 14 118 13 [1,3,12,11,10,0,5,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92142 : Forces 14 118 13 [1,3,0,11,10,12,5,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92143 : Forces 14 118 13 [1,3,0,11,10,0,5,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92144 : Forces 14 118 13 [1,3,0,11,10,0,5,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52808 : Forces 14 118 12 [1,3,0,11,10,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step92140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92141⟩, True.intro⟩, True.intro⟩, step92142⟩, True.intro⟩, step92143⟩, True.intro⟩, step92144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92145 : Forces 14 118 13 [1,3,0,0,10,11,5,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92146 : Forces 14 118 13 [1,3,12,0,10,11,5,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135618 : Forces 14 118 14 [1,3,0,12,10,11,5,0,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135619 : Forces 14 118 14 [1,3,13,12,10,11,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162219 : Forces 14 118 15 [1,3,0,12,10,11,5,13,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162220 : Forces 14 118 15 [1,3,14,12,10,11,5,13,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162221 : Forces 14 118 15 [1,3,0,12,10,11,5,13,6,14,8,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step135620 : Forces 14 118 14 [1,3,0,12,10,11,5,13,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135621 : Forces 14 118 14 [1,3,0,12,10,11,5,0,6,13,8,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step92147 : Forces 14 118 13 [1,3,0,12,10,11,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step135618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135620⟩, True.intro⟩, step135621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92148 : Forces 14 118 13 [1,3,0,0,10,11,5,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92149 : Forces 14 118 13 [1,3,0,0,10,11,5,0,6,12,8,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step52809 : Forces 14 118 12 [1,3,0,0,10,11,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step92145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92146⟩, step92147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92148⟩, True.intro⟩, step92149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52810 : Forces 14 118 12 [1,3,0,0,10,0,5,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step52811 : Forces 14 118 12 [1,3,0,0,10,0,5,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step28626 : Forces 14 118 11 [1,3,0,0,10,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step52806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52807⟩, step52808⟩, True.intro⟩, step52809⟩, True.intro⟩, step52810⟩, True.intro⟩, step52811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28627 : Forces 14 118 11 [1,3,0,0,0,10,5,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28628 : Forces 14 118 11 [1,3,0,0,0,0,5,10,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step28629 : Forces 14 118 11 [1,3,0,0,0,0,5,0,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step15236 : Forces 14 118 10 [1,3,0,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step28623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28624⟩, step28625⟩, step28626⟩, step28627⟩, True.intro⟩, step28628⟩, True.intro⟩, step28629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7370 : Forces 14 118 9 [1,3,0,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15236
  decide +kernel

theorem step3192 : Forces 14 118 8 [1,3,0,0,0,0,5,0,0,6,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36b94839344f34518828c2),(2,p 0x6db356a2aa9283913cd24418820c2),(2,p 0x1b356b26990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3193 : Forces 14 118 8 [1,3,7,0,0,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51754a41c8a268a41852082902),(1,p 0x36d9ab51754941c89e58a41842082102),(1,p 0x365ad65484207962108),(1,p 0xd96b59321081e294a)] ?_
  decide +kernel

theorem step3194 : Forces 14 118 8 [1,3,0,7,0,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(122,p 0x36d9ab51b5ca41c9a239482c518828c2),(122,p 0x36d9ab5195ca41c9a239482c518828c2),(122,p 0x36d9ab51954a41c9a239482c518828c2),(244,p 0x36d9ab51754a41c99e39482c418820c2),(122,p 0x36d9ab51754a41c89e39482c418820c2),(488,p 0x36d9ab51754941c89e39482c418820c2),(121,p 0x36d9ab51554941c89a294824418820c2)] ?_
  decide +kernel

theorem step7371 : Forces 14 118 9 [1,3,0,0,7,0,5,0,0,6,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c990628f34518828c2),(2,p 0x36d9ab51554941c88e628d24418820c2),(2,p 0xd9ab5934c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7372 : Forces 14 118 9 [1,3,8,0,7,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(395,p 0x1b6cd5a8daa520e44831478a41852082902),(658,p 0x1b6cd5a8baa520e44831468a41852082902),(131,p 0x1b6cb5a8aa2420e3c73142108),(132,p 0xdae5ad455121071e318a),(263,p 0x365ad6548420398c),(789,p 0x365ad64c8420318c)] ?_
  decide +kernel

theorem step7373 : Forces 14 118 9 [1,3,0,8,7,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(167,p 0x1b6cd5a8dae520e4c8314418834518828c2),(666,p 0x1b6cd5a8dae520e4c8314398834518828c2),(167,p 0x1b6cd5a8aaa4a0e448314398834518828c2)] ?_
  decide +kernel

theorem step7374 : Forces 14 118 9 [1,3,0,0,7,8,5,0,0,6,0,0,2] [] Required := by
  refine priced 10007 [(74,p 0x1b6cd5a8db66a0e2d061682913c718838c2),(445,p 0x1b6cd5a8dae5a0e29061482913c718838c2),(296,p 0x6db356a2a990838b1c318818c2),(148,p 0x6db356a2a890838b1c318818c2),(296,p 0x6db2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step7375 : Forces 14 118 9 [1,3,0,0,7,0,5,8,0,6,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step7376 : Forces 14 118 9 [1,3,0,0,7,0,5,0,8,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd5a86ad25ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step7377 : Forces 14 118 9 [1,3,0,0,7,0,5,0,0,6,8,0,2] [] Required := by
  refine priced 10002 [(204,p 0x1b358b1ac51b5ca41c990628f34518828c2),(510,p 0x1b358b1ac51b5ca41c890628f2c518828c2),(306,p 0x1b358b1ac51754941c890628b2c418820c2),(409,p 0x1b358b1ac51544841c88e628b1c318818c2)] ?_
  decide +kernel

theorem step15237 : Forces 14 118 10 [1,3,0,0,7,0,5,0,0,6,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52812 : Forces 14 118 12 [1,3,9,0,7,0,5,0,0,6,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step52813 : Forces 14 118 12 [1,3,9,11,7,0,5,0,0,6,0,8,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step52814 : Forces 14 118 12 [1,3,9,0,7,11,5,0,0,6,0,8,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad46d5290712830841478c41852082902),(454,p 0x366ad45d5290710830841478a41852082902),(455,p 0xc96b51544841c2108),(1363,p 0x2d6b264210)] ?_
  decide +kernel

theorem step52815 : Forces 14 118 12 [1,3,9,0,7,0,5,11,0,6,0,8,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad45ca4a0524e44831468a41852082902),(666,p 0x366ad45ca4a0524e44831458a41842082102),(667,p 0x16b5894a4318c),(667,p 0x318c)] ?_
  decide +kernel

theorem step52816 : Forces 14 118 12 [1,3,9,0,7,0,5,0,11,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831478a41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step52817 : Forces 14 118 12 [1,3,9,0,7,0,5,0,0,6,11,8,2] [] Required := by
  refine priced 9999 [(312,p 0xcaa4a0e44831468a41852082902),(1,p 0xcaa4a0e44731458a41852082902),(312,p 0xbaa4a0e44731458a41852082902),(1562,p 0x2a990838f1cc5162106),(1250,p 0x264210)] ?_
  decide +kernel

theorem step28630 : Forces 14 118 11 [1,3,9,0,7,0,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step52812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52813⟩, True.intro⟩, step52814⟩, True.intro⟩, step52815⟩, step52816⟩, True.intro⟩, step52817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15238 : Forces 14 118 10 [1,3,9,0,7,0,5,0,0,6,0,8,2] [] Required := by
  refine advance 11 13 ?_ step28630
  decide +kernel

theorem step15239 : Forces 14 118 10 [1,3,0,9,7,0,5,0,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8dae520e448314418834518828c2)] ?_
  decide +kernel

theorem step15240 : Forces 14 118 10 [1,3,0,0,7,9,5,0,0,6,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step15241 : Forces 14 118 10 [1,3,0,0,7,0,5,9,0,6,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step15242 : Forces 14 118 10 [1,3,0,0,7,0,5,0,9,6,0,8,2] [] Required := by
  refine priced 10004 [(244,p 0x6cd5a86ad25ca41c992628f2c518828c2),(732,p 0x6cd5a86ad254a41c990628f2c518828c2),(244,p 0x365ad44c841c78e62891c318818c2),(487,p 0x18c6)] ?_
  decide +kernel

theorem step15243 : Forces 14 118 10 [1,3,0,0,7,0,5,0,0,6,9,8,2] [] Required := by
  refine priced 10001 [(605,p 0x1b5ca41c990628f2c518828c2),(80,p 0x1754a41c890628f2c518828c2),(81,p 0x1754a41c890628d2c518828c2),(81,p 0x1754941c890628d2c518828c2),(322,p 0x154c841c88e628b24318818c2),(41,p 0x154c841c88e628b1c318818c2),(322,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7378 : Forces 14 118 9 [1,3,0,0,7,0,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step15237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15238⟩, step15239⟩, True.intro⟩, step15240⟩, True.intro⟩, step15241⟩, step15242⟩, True.intro⟩, step15243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3195 : Forces 14 118 8 [1,3,0,0,7,0,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step7371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7372⟩, step7373⟩, True.intro⟩, step7374⟩, True.intro⟩, step7375⟩, step7376⟩, True.intro⟩, step7377⟩, step7378⟩, True.intro⟩
  decide +kernel

theorem step7379 : Forces 14 118 9 [1,3,0,0,0,7,5,0,0,6,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c4a0c44f34518828c2),(2,p 0x36d9ab51554941c420c3cd24418820c2),(2,p 0x6cd5ac9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7380 : Forces 14 118 9 [1,3,8,0,0,7,5,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step7381 : Forces 14 118 9 [1,3,0,8,0,7,5,0,0,6,0,0,2] [] Required := by
  refine priced 10002 [(184,p 0x1b6cd5a8dae520e29062241483c718838c2),(1043,p 0x1b6cd5a8baa4a0e25061e394824418820c2),(123,p 0x1b6cd5a8ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step7382 : Forces 14 118 9 [1,3,0,0,8,7,5,0,0,6,0,0,2] [] Required := by
  refine priced 10007 [(74,p 0x1b6cd5a8db66a0e2d061682913c718838c2),(445,p 0x1b6cd5a8dae5a0e29061482913c718838c2),(296,p 0x6db356a2a990838b1c318818c2),(148,p 0x6db356a2a890838b1c318818c2),(296,p 0x6db2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step7383 : Forces 14 118 9 [1,3,0,0,0,7,5,8,0,6,0,0,2] [] Required := by
  refine priced 10001 [(351,p 0x1b6cd5a8b94940a49c4a4c44f2c418820c2),(351,p 0x1b6cd5a8a94940a49c4a4c44d24418820c2),(175,p 0xdb66ad454a4a04a4e44d24418820c2),(527,p 0xdb66ad454a4a04a4e3cd24418820c2),(175,p 0xdb66ad454a4a04a4e3cd24318818c2),(175,p 0x6cb5ac52523c91c318818c2)] ?_
  decide +kernel

theorem step7384 : Forces 14 118 9 [1,3,0,0,0,7,5,0,8,6,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd5a86ad25ca41c520c4cf34518828c2),(1,p 0x1b6cd5a86ad254a41c4a0c3cf2c418820c2),(1,p 0x365ad62c91c318818c2)] ?_
  decide +kernel

theorem step7385 : Forces 14 118 9 [1,3,0,0,0,7,5,0,0,6,8,0,2] [] Required := by
  refine priced 10000 [(281,p 0x1b358b1ac51b5ca41c520c44f34518828c2),(147,p 0x1b358b1ac51b5ca41c4a0c44f24418820c2),(603,p 0x1b358b1ac51754941c420c44d24418820c2),(348,p 0x1b358b1ac51744841c420c3cd24418820c2),(174,p 0x366b16318a2a42103c91c318818c2)] ?_
  decide +kernel

theorem step15244 : Forces 14 118 10 [1,3,0,0,0,7,5,0,0,6,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step15245 : Forces 14 118 10 [1,3,9,0,0,7,5,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step15246 : Forces 14 118 10 [1,3,0,9,0,7,5,0,0,6,0,8,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8daa520e290622394834518828c2),(454,p 0x6cd5a8baa4a0e21061e394824418820c2),(455,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15247 : Forces 14 118 10 [1,3,0,0,9,7,5,0,0,6,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step15248 : Forces 14 118 10 [1,3,0,0,0,7,5,9,0,6,0,8,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step15249 : Forces 14 118 10 [1,3,0,0,0,7,5,0,9,6,0,8,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a86ad254a41c520c44f34518828c2),(351,p 0x6cd5a86ad254a41c4a0c44f2c418820c2),(351,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(351,p 0xb5ac42103491c318818c2),(175,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step15250 : Forces 14 118 10 [1,3,0,0,0,7,5,0,0,6,9,8,2] [] Required := by
  refine priced 100 [(2,p 0x1b54941c420c3cd24418820c2),(3,p 0x1b54841c420c3cd24418820c2),(2,p 0x1754841c420c3cd24418820c2),(1,p 0x174c841c420c3cd24418820c2),(8,p 0x174c841c420c3cd24318818c2),(3,p 0x174c841c420c34d24318818c2),(1,p 0x154c841c420c34d24318818c2),(1,p 0x2a421034d24318818c2)] ?_
  decide +kernel

theorem step7386 : Forces 14 118 9 [1,3,0,0,0,7,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step15244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15245⟩, step15246⟩, step15247⟩, True.intro⟩, True.intro⟩, step15248⟩, step15249⟩, True.intro⟩, step15250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3196 : Forces 14 118 8 [1,3,0,0,0,7,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step7379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7380⟩, step7381⟩, step7382⟩, True.intro⟩, True.intro⟩, step7383⟩, step7384⟩, True.intro⟩, step7385⟩, step7386⟩, True.intro⟩
  decide +kernel

theorem step3197 : Forces 14 118 8 [1,3,0,0,0,0,5,7,0,6,0,0,2] [] Required := by
  refine priced 10003 [(714,p 0x36d9ab517292814939144f2c418820c2),(715,p 0x36d9ab517292814939144b2c418820c2)] ?_
  decide +kernel

theorem step3198 : Forces 14 118 8 [1,3,0,0,0,0,5,0,7,6,0,0,2] [] Required := by
  refine priced 10004 [(303,p 0x36d9ab50d5a4b94839544f34518828c2),(152,p 0x36d9ab50d5a4a94839544f2c518828c2),(303,p 0x36d9ab50d5a4a94839344f2c518828c2),(303,p 0x36d9ab50d5a4a9483933cd2c418820c2),(151,p 0x1b2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step3199 : Forces 14 118 8 [1,3,0,0,0,0,5,0,0,6,7,0,2] [] Required := by
  refine priced 10002 [(216,p 0x366b16358a36b96839344f34518828c2),(16,p 0x366b16358a36b94839344f34518828c2),(216,p 0x366b16358a36b94839144f2c518828c2),(201,p 0x366b16358a32a92839144f2c418820c2),(155,p 0x366b16358a2ea9283913cd2c418820c2),(31,p 0x366b16358a2ea9283913cd24418820c2),(185,p 0x366b16358a2ea9283913cb24418820c2),(170,p 0x366b16358a2aa9283913cb24418820c2),(16,p 0x366b16358a2a89083913cb24418820c2),(262,p 0x366b16358a2a89083913cb1c318818c2),(16,p 0x366b16358a2a890838f3cb1c318818c2)] ?_
  decide +kernel

end Pure14L118
