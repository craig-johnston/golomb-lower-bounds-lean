import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62673 : Forces 13 101 10 [1,3,0,0,0,0,5,0,7,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step62674 : Forces 13 101 10 [1,3,9,0,0,0,5,0,7,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step115642 : Forces 13 101 11 [1,3,0,9,0,0,5,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115643 : Forces 13 101 11 [1,3,10,9,0,0,5,0,7,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step183699 : Forces 13 101 12 [1,3,0,9,10,0,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183700 : Forces 13 101 12 [1,3,11,9,10,0,5,0,7,0,2,6] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step271425 : Forces 13 101 13 [1,3,0,9,10,11,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271426 : Forces 13 101 13 [1,3,12,9,10,11,5,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271427 : Forces 13 101 13 [1,3,0,9,10,11,5,12,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271428 : Forces 13 101 13 [1,3,0,9,10,11,5,0,7,12,2,6] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step183701 : Forces 13 101 12 [1,3,0,9,10,11,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271427⟩, True.intro⟩, step271428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183702 : Forces 13 101 12 [1,3,0,9,10,0,5,11,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step183703 : Forces 13 101 12 [1,3,0,9,10,0,5,0,7,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115644 : Forces 13 101 11 [1,3,0,9,10,0,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183700⟩, True.intro⟩, True.intro⟩, step183701⟩, True.intro⟩, step183702⟩, True.intro⟩, step183703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183704 : Forces 13 101 12 [1,3,0,9,0,10,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step183705 : Forces 13 101 12 [1,3,11,9,0,10,5,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271429 : Forces 13 101 13 [1,3,0,9,11,10,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271430 : Forces 13 101 13 [1,3,12,9,11,10,5,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step359443 : Forces 13 101 14 [1,3,0,9,11,10,5,12,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359444 : Forces 13 101 14 [1,3,13,9,11,10,5,12,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step359445 : Forces 13 101 14 [1,3,0,9,11,10,5,12,7,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271431 : Forces 13 101 13 [1,3,0,9,11,10,5,12,7,0,2,6] [] Required := by
  refine splitGap ?_ step359443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271432 : Forces 13 101 13 [1,3,0,9,11,10,5,0,7,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183706 : Forces 13 101 12 [1,3,0,9,11,10,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271431⟩, True.intro⟩, step271432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271433 : Forces 13 101 13 [1,3,0,9,0,10,5,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271434 : Forces 13 101 13 [1,3,12,9,0,10,5,11,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step359446 : Forces 13 101 14 [1,3,0,9,12,10,5,11,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359447 : Forces 13 101 14 [1,3,13,9,12,10,5,11,7,0,2,6] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step359448 : Forces 13 101 14 [1,3,0,9,12,10,5,11,7,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step271435 : Forces 13 101 13 [1,3,0,9,12,10,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step359446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271436 : Forces 13 101 13 [1,3,0,9,0,10,5,11,7,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183707 : Forces 13 101 12 [1,3,0,9,0,10,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271434⟩, True.intro⟩, step271435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183708 : Forces 13 101 12 [1,3,0,9,0,10,5,0,7,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115645 : Forces 13 101 11 [1,3,0,9,0,10,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183705⟩, True.intro⟩, step183706⟩, True.intro⟩, True.intro⟩, step183707⟩, True.intro⟩, step183708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183709 : Forces 13 101 12 [1,3,0,9,0,0,5,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step183710 : Forces 13 101 12 [1,3,11,9,0,0,5,10,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183711 : Forces 13 101 12 [1,3,0,9,11,0,5,10,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271437 : Forces 13 101 13 [1,3,0,9,0,11,5,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271438 : Forces 13 101 13 [1,3,12,9,0,11,5,10,7,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271439 : Forces 13 101 13 [1,3,0,9,12,11,5,10,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step271440 : Forces 13 101 13 [1,3,0,9,0,11,5,10,7,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183712 : Forces 13 101 12 [1,3,0,9,0,11,5,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271438⟩, True.intro⟩, step271439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183713 : Forces 13 101 12 [1,3,0,9,0,0,5,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step115646 : Forces 13 101 11 [1,3,0,9,0,0,5,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183710⟩, True.intro⟩, step183711⟩, step183712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115647 : Forces 13 101 11 [1,3,0,9,0,0,5,0,7,10,2,6] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step62675 : Forces 13 101 10 [1,3,0,9,0,0,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115643⟩, True.intro⟩, step115644⟩, step115645⟩, True.intro⟩, step115646⟩, True.intro⟩, step115647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115648 : Forces 13 101 11 [1,3,0,0,9,0,5,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step183714 : Forces 13 101 12 [1,3,10,0,9,0,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183715 : Forces 13 101 12 [1,3,10,11,9,0,5,0,7,0,2,6] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step271441 : Forces 13 101 13 [1,3,10,0,9,11,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271442 : Forces 13 101 13 [1,3,10,12,9,11,5,0,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step434471 : Forces 13 101 16 [1,3,10,0,9,11,5,12,7,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434472 : Forces 13 101 16 [1,3,10,15,9,11,5,12,7,0,2,6] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step434473 : Forces 13 101 16 [1,3,10,0,9,11,5,12,7,15,2,6] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step409304 : Forces 13 101 15 [1,3,10,0,9,11,5,12,7,0,2,6] [] Required := by
  refine splitGap ?_ step434471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359449 : Forces 13 101 14 [1,3,10,0,9,11,5,12,7,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409304
  decide +kernel

theorem step271443 : Forces 13 101 13 [1,3,10,0,9,11,5,12,7,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359449
  decide +kernel

theorem step271444 : Forces 13 101 13 [1,3,10,0,9,11,5,0,7,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183716 : Forces 13 101 12 [1,3,10,0,9,11,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271443⟩, True.intro⟩, step271444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271445 : Forces 13 101 13 [1,3,10,0,9,0,5,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step271446 : Forces 13 101 13 [1,3,10,12,9,0,5,11,7,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x192d4922398a)] ?_
  decide +kernel

theorem step434474 : Forces 13 101 16 [1,3,10,0,9,12,5,11,7,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434475 : Forces 13 101 16 [1,3,10,15,9,12,5,11,7,0,2,6] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step434476 : Forces 13 101 16 [1,3,10,0,9,12,5,11,7,15,2,6] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step409305 : Forces 13 101 15 [1,3,10,0,9,12,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step434474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359450 : Forces 13 101 14 [1,3,10,0,9,12,5,11,7,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409305
  decide +kernel

theorem step271447 : Forces 13 101 13 [1,3,10,0,9,12,5,11,7,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359450
  decide +kernel

theorem step271448 : Forces 13 101 13 [1,3,10,0,9,0,5,11,7,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183717 : Forces 13 101 12 [1,3,10,0,9,0,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271446⟩, True.intro⟩, step271447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183718 : Forces 13 101 12 [1,3,10,0,9,0,5,0,7,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115649 : Forces 13 101 11 [1,3,10,0,9,0,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183715⟩, True.intro⟩, step183716⟩, True.intro⟩, step183717⟩, True.intro⟩, step183718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183719 : Forces 13 101 12 [1,3,0,10,9,0,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183720 : Forces 13 101 12 [1,3,11,10,9,0,5,0,7,0,2,6] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step271449 : Forces 13 101 13 [1,3,0,10,9,11,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271450 : Forces 13 101 13 [1,3,12,10,9,11,5,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271451 : Forces 13 101 13 [1,3,0,10,9,11,5,12,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271452 : Forces 13 101 13 [1,3,0,10,9,11,5,0,7,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183721 : Forces 13 101 12 [1,3,0,10,9,11,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271451⟩, True.intro⟩, step271452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183722 : Forces 13 101 12 [1,3,0,10,9,0,5,11,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step183723 : Forces 13 101 12 [1,3,0,10,9,0,5,0,7,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115650 : Forces 13 101 11 [1,3,0,10,9,0,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183720⟩, True.intro⟩, True.intro⟩, step183721⟩, True.intro⟩, step183722⟩, True.intro⟩, step183723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183724 : Forces 13 101 12 [1,3,0,0,9,10,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183725 : Forces 13 101 12 [1,3,11,0,9,10,5,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271453 : Forces 13 101 13 [1,3,0,11,9,10,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271454 : Forces 13 101 13 [1,3,12,11,9,10,5,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271455 : Forces 13 101 13 [1,3,0,11,9,10,5,12,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step271456 : Forces 13 101 13 [1,3,0,11,9,10,5,0,7,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183726 : Forces 13 101 12 [1,3,0,11,9,10,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271455⟩, True.intro⟩, step271456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271457 : Forces 13 101 13 [1,3,0,0,9,10,5,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271458 : Forces 13 101 13 [1,3,12,0,9,10,5,11,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271459 : Forces 13 101 13 [1,3,0,12,9,10,5,11,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step271460 : Forces 13 101 13 [1,3,0,0,9,10,5,11,7,12,2,6] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step183727 : Forces 13 101 12 [1,3,0,0,9,10,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271458⟩, step271459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183728 : Forces 13 101 12 [1,3,0,0,9,10,5,0,7,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115651 : Forces 13 101 11 [1,3,0,0,9,10,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183725⟩, step183726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183727⟩, True.intro⟩, step183728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183729 : Forces 13 101 12 [1,3,0,0,9,0,5,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step183730 : Forces 13 101 12 [1,3,11,0,9,0,5,10,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183731 : Forces 13 101 12 [1,3,0,11,9,0,5,10,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271461 : Forces 13 101 13 [1,3,0,0,9,11,5,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271462 : Forces 13 101 13 [1,3,12,0,9,11,5,10,7,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271463 : Forces 13 101 13 [1,3,0,12,9,11,5,10,7,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step271464 : Forces 13 101 13 [1,3,0,0,9,11,5,10,7,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183732 : Forces 13 101 12 [1,3,0,0,9,11,5,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271462⟩, step271463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183733 : Forces 13 101 12 [1,3,0,0,9,0,5,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step115652 : Forces 13 101 11 [1,3,0,0,9,0,5,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183730⟩, step183731⟩, True.intro⟩, step183732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115653 : Forces 13 101 11 [1,3,0,0,9,0,5,0,7,10,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step62676 : Forces 13 101 10 [1,3,0,0,9,0,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115649⟩, step115650⟩, True.intro⟩, step115651⟩, True.intro⟩, step115652⟩, True.intro⟩, step115653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115654 : Forces 13 101 11 [1,3,0,0,0,9,5,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step115655 : Forces 13 101 11 [1,3,10,0,0,9,5,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step183734 : Forces 13 101 12 [1,3,0,10,0,9,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step183735 : Forces 13 101 12 [1,3,11,10,0,9,5,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271465 : Forces 13 101 13 [1,3,0,10,11,9,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271466 : Forces 13 101 13 [1,3,12,10,11,9,5,0,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step359451 : Forces 13 101 14 [1,3,0,10,11,9,5,12,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359452 : Forces 13 101 14 [1,3,13,10,11,9,5,12,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step359453 : Forces 13 101 14 [1,3,0,10,11,9,5,12,7,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step271467 : Forces 13 101 13 [1,3,0,10,11,9,5,12,7,0,2,6] [] Required := by
  refine splitGap ?_ step359451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271468 : Forces 13 101 13 [1,3,0,10,11,9,5,0,7,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183736 : Forces 13 101 12 [1,3,0,10,11,9,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271467⟩, True.intro⟩, step271468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271469 : Forces 13 101 13 [1,3,0,10,0,9,5,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271470 : Forces 13 101 13 [1,3,12,10,0,9,5,11,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step359454 : Forces 13 101 14 [1,3,0,10,12,9,5,11,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359455 : Forces 13 101 14 [1,3,13,10,12,9,5,11,7,0,2,6] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step359456 : Forces 13 101 14 [1,3,0,10,12,9,5,11,7,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271471 : Forces 13 101 13 [1,3,0,10,12,9,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step359454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271472 : Forces 13 101 13 [1,3,0,10,0,9,5,11,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183737 : Forces 13 101 12 [1,3,0,10,0,9,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271470⟩, True.intro⟩, step271471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183738 : Forces 13 101 12 [1,3,0,10,0,9,5,0,7,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115656 : Forces 13 101 11 [1,3,0,10,0,9,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183735⟩, True.intro⟩, step183736⟩, True.intro⟩, True.intro⟩, step183737⟩, True.intro⟩, step183738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183739 : Forces 13 101 12 [1,3,0,0,10,9,5,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183740 : Forces 13 101 12 [1,3,11,0,10,9,5,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271473 : Forces 13 101 13 [1,3,0,11,10,9,5,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271474 : Forces 13 101 13 [1,3,12,11,10,9,5,0,7,0,2,6] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step271475 : Forces 13 101 13 [1,3,0,11,10,9,5,12,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step271476 : Forces 13 101 13 [1,3,0,11,10,9,5,0,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183741 : Forces 13 101 12 [1,3,0,11,10,9,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271475⟩, True.intro⟩, step271476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271477 : Forces 13 101 13 [1,3,0,0,10,9,5,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271478 : Forces 13 101 13 [1,3,12,0,10,9,5,11,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271479 : Forces 13 101 13 [1,3,0,12,10,9,5,11,7,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271480 : Forces 13 101 13 [1,3,0,0,10,9,5,11,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183742 : Forces 13 101 12 [1,3,0,0,10,9,5,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271478⟩, step271479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183743 : Forces 13 101 12 [1,3,0,0,10,9,5,0,7,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115657 : Forces 13 101 11 [1,3,0,0,10,9,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183740⟩, step183741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183742⟩, True.intro⟩, step183743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183744 : Forces 13 101 12 [1,3,0,0,0,9,5,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step183745 : Forces 13 101 12 [1,3,11,0,0,9,5,10,7,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183746 : Forces 13 101 12 [1,3,0,11,0,9,5,10,7,0,2,6] [] Required := by
  refine priced 10002 [(476,p 0x64c52462902d472639482c518828c2),(953,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step271481 : Forces 13 101 13 [1,3,0,0,11,9,5,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271482 : Forces 13 101 13 [1,3,12,0,11,9,5,10,7,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271483 : Forces 13 101 13 [1,3,0,12,11,9,5,10,7,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271484 : Forces 13 101 13 [1,3,0,0,11,9,5,10,7,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step183747 : Forces 13 101 12 [1,3,0,0,11,9,5,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271482⟩, step271483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183748 : Forces 13 101 12 [1,3,0,0,0,9,5,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step115658 : Forces 13 101 11 [1,3,0,0,0,9,5,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183745⟩, step183746⟩, step183747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115659 : Forces 13 101 11 [1,3,0,0,0,9,5,0,7,10,2,6] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step62677 : Forces 13 101 10 [1,3,0,0,0,9,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115655⟩, step115656⟩, step115657⟩, True.intro⟩, True.intro⟩, step115658⟩, True.intro⟩, step115659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62678 : Forces 13 101 10 [1,3,0,0,0,0,5,9,7,0,2,6] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step62679 : Forces 13 101 10 [1,3,0,0,0,0,5,0,7,9,2,6] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29456 : Forces 13 101 9 [1,3,0,0,0,0,5,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step62673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62674⟩, step62675⟩, step62676⟩, step62677⟩, True.intro⟩, step62678⟩, True.intro⟩, step62679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13554 : Forces 13 101 8 [1,3,0,0,0,0,5,0,7,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29456
  decide +kernel

theorem step13555 : Forces 13 101 8 [1,3,0,0,0,0,5,0,0,7,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838f2cb1c318818c2),(3334,p 0x4c84206962108)] ?_
  decide +kernel

theorem step6399 : Forces 13 101 7 [1,3,0,0,0,0,0,5,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d344f2c518828c2),(1,p 0x64c62ccb24a504d13cd24418820c2),(1,p 0x64c62cca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6400 : Forces 13 101 7 [1,3,6,0,0,0,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a9a268c41852082902),(222,p 0x3263166593128269a268c41852082902),(126,p 0x3263166592d28268a268a41852082902),(159,p 0x3263166572928268a258a41852082902),(601,p 0xc98c5994c94a08a26922106),(32,p 0xc98c5994c94a089a5922106),(31,p 0x3263165494a489a294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step6401 : Forces 13 101 7 [1,3,0,6,0,0,0,5,0,0,2,0] [] Required := by
  refine priced 10001 [(148,p 0x32631665931282e9a2414834618830c2),(503,p 0x32631665931282e9a2414834518828c2),(296,p 0x32631665729282289a314824418820c2),(236,p 0x32631665525282289a294824418820c2),(60,p 0x3263162d4a1e318c),(59,p 0xc630318c)] ?_
  decide +kernel

theorem step6402 : Forces 13 101 7 [1,3,0,0,6,0,0,5,0,0,2,0] [] Required := by
  refine priced 9997 [(256,p 0x32631665931282e992629134618830c2),(257,p 0x32631665931282a990628f2c518828c2),(256,p 0x326316659312826890628d2c518828c2),(769,p 0x32631665325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
